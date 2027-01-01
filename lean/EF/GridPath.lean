module
public import EF.GridMetric

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
universe u v z
variable {ι : Type u} [DecidableEq ι] [Fintype ι] {δ : Type z} [Fintype δ]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}
variable {x y : ι → ℤ} {D : ℕ}

/-- All clauses concern p[0] through p[n]. Monotonicity uses the
endpoint orientation independently in each integer coordinate. -/
structure Path (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ) (w : ι → δ → ℤ) (s : δ → ℤ)
    (D : ℕ) (x y : ι → ℤ) (n : ℕ) (p : ℕ → ι → ℤ) : Prop where
  start : p 0 = x
  finish : p n = y
  legal : ∀ i ≤ n, p i ∈ X ∧ weight w (p i) = s
  monotone : ∀ i j, i ≤ j → j ≤ n → ∀ k,
    (x k ≤ y k → p i k ≤ p j k) ∧ (y k ≤ x k → p j k ≤ p i k)
  small : ∀ i < n, 2 ≤ dist (p i) (p (i+1)) ∧ dist (p i) (p (i+1)) ≤ bound X w D
  length : (∑ i ∈ range n, dist (p i) (p (i+1))) = dist x y
  rising : ∀ i j, i ≤ j → j < n → rate c (p i) (p (i+1)) ≤ rate c (p j) (p (j+1))
  first : ∀ i j, i < j → j ≤ n → rate c (p i) (p (i+1)) ≤ rate c (p i) (p j)
  chord : ∀ i j k, i ≤ j → j ≤ k → k ≤ n → dist (p i) (p k) * c (p j) ≤
    dist (p j) (p k) * c (p i) + dist (p i) (p j) * c (p k)
  sublevel : ∀ a, c x ≤ a → c y ≤ a → ∀ i ≤ n, c (p i) ≤ a
  decreasing : (∀ z ∈ X, weight w z = s → c y ≤ c z) →
    ∀ i j, i ≤ j → j ≤ n → c (p j) ≤ c (p i)

/-- Project a binary trace when one endpoint has no slots at each
coordinate. No cancellation is possible at any step or subpath. -/
theorem project_path {α : Type v} [Fintype α] [DecidableEq α] {g : α → ι}
    {A B : Finset α} {n : ℕ} {p : ℕ → Finset α}
    (a : point (floor x y) g A = x) (b : point (floor x y) g B = y)
    (m : MConvex X c)
    (t : LP.Walk.Trace (family X (floor x y) g) (fun C => c (point (floor x y) g C))
      (w ∘ g) (fun i => s i - weight w (floor x y) i) D A B n p) :
    Path X c w s D x y n (fun i => point (floor x y) g (p i)) := by
  let l := floor x y
  let q i := point l g (p i)
  have start : q 0 = x := by unfold q; rw [t.start]; exact a
  have finish : q n = y := by unfold q; rw [t.finish]; exact b
  have dir (i j) (ij : i ≤ j) (jn : j ≤ n) (k) :
      (x k ≤ y k → keeps g k (p i) (p j)) ∧ (y k ≤ x k → keeps g k (p j) (p i)) :=
    oriented (A := p 0) (B := p n) start finish
      (t.nested (Nat.zero_le i) ij jn).2 (t.nested ij jn le_rfl).2 k
  have len (i j) (ij : i ≤ j) (jn : j ≤ n) :
      dist (q i) (q j) = LP.Walk.len (p i) (p j) :=
    isometric l (fun k => (le_total (x k) (y k)).imp (dir i j ij jn k).1 (dir i j ij jn k).2)
  have sl (i j) (ij : i ≤ j) (jn : j ≤ n) :
      rate c (q i) (q j) = LP.Walk.slope (fun C => c (point l g C)) (p i) (p j) := by
    rw [rate,len i j ij jn]
    rfl
  change Path _ _ _ _ _ _ _ _ q
  refine ⟨start,finish,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h,e⟩ := t.legal i hi
    exact ⟨mem_family.mp h,(target l g w (p i) s).mp e⟩
  · intro i j ij jn k
    obtain ⟨u,v⟩ := dir i j ij jn k
    exact ⟨fun h => (u h).le l,fun h => (v h).le l⟩
  · intro i hi
    rw [len i (i+1) (by omega) hi]
    have f := t.first i hi
    exact ⟨LP.Walk.two (m.lift l g) (t.legal i hi.le).1 f.member f.move,
      (t.small i hi).trans (bound_lift X l g w D)⟩
  · calc
      _ = ∑ i ∈ range n, LP.Walk.len (p i) (p (i+1)) :=
        sum_congr rfl fun i hi => len i (i+1) (by omega) (mem_range.mp hi)
      _ = _ := by rw [t.length le_rfl,← start,← finish,len 0 n (by omega) le_rfl,t.start]
  · intro i j ij jn
    rw [sl i (i+1) (by omega) (by omega),sl j (j+1) (by omega) jn]
    exact t.monotone ij jn
  · intro i j ij jn
    rw [sl i (i+1) (by omega) (by omega),sl i j ij.le jn]
    exact (t.first i (by omega)).minimum _ (t.legal j jn).1 (t.legal j jn).2
      (t.along ij.le jn) (t.separate ij jn)
  · intro i j k ij jk kn
    rw [len i k (by omega) kn,len j k jk kn,len i j ij (by omega)]
    exact t.chord ij jk kn
  · intro r lo hi i h
    exact t.sublevel (a ▸ lo : c (point l g A) ≤ r) (b ▸ hi : c (point l g B) ≤ r) i h
  intro best i j ij jn
  refine t.decreasing ?_ ij jn
  intro C hc ec
  rw [b]
  exact best _ (mem_family.mp hc) ((target l g w C s).mp ec)

/-- Bounded conformal convex paths on every fixed-weight fibre of an
integer M-convex domain. The domain can be infinite, and no optimality
or boundedness of the cost is assumed. -/
theorem MConvex.path (m : MConvex X c) (D : ℕ)
    (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    (hx : x ∈ X) (hy : y ∈ X) (ex : weight w x = s) (ey : weight w y = s) :
    ∃ n p, Path X c w s D x y n p := by
  obtain ⟨A,ha,B,hb,a,b⟩ := endpoints hx hy
  let g := tag (width x y)
  let l := floor x y
  have ea := (target l g w A s).mpr ((congrArg (weight w) a).trans ex)
  have eb := (target l g w B s).mpr ((congrArg (weight w) b).trans ey)
  obtain ⟨n,p,t⟩ := LP.Walk.trace (m.lift l g) D (w := w ∘ g)
    (fun e f => diam (g e) (g f)) ha hb ea eb
  exact ⟨n,_,project_path a b m t⟩

end EF.Grid
end
