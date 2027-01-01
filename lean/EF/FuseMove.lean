module
public import EF.FuseOpt

@[expose] public section
open Finset
namespace EF.Fusion
universe u v w
variable {α : Type u} {Γ : Type v} {ι : Type w} [DecidableEq ι]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
variable {d : Finset α → ι → ℕ} {C D : Finset α} {a b x y : ι}

/-- A hidden deficit in one component of the merged column is exactly
one unit. The other component has a surplus. -/
theorem remaining (ne : a ≠ b) (sc : d C a ≤ 1) (sd : d D a ≤ 1)
    (neg : d C y < d D y)
    (blocked : ¬fuse d a b C (toIndex a b y) < fuse d a b D (toIndex a b y)) :
    ∃ z, ((y = a ∧ z = b) ∨ (y = b ∧ z = a)) ∧ d D z < d C z ∧ d D y = d C y + 1 := by
  have inside : toIndex a b y = b := by
    by_contra out
    rw [original out,original out] at blocked
    exact blocked neg
  rw [inside] at blocked
  simp [fuse,ne.symm] at blocked
  rcases (fiber ne y).mp inside with rfl|rfl
  · exact ⟨b,.inl ⟨rfl,rfl⟩,by omega,by omega⟩
  · exact ⟨a,.inr ⟨rfl,rfl⟩,by omega,by omega⟩

variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- At most two elementary steps suffice to send one unit out of any
surplus column in the coarsened labeling. -/
theorem move (pr : Projected 𝓑 cost d) (ne : a ≠ b) (small : ∀ H ∈ 𝓑, d H a ≤ 1)
    (hc : Best 𝓑 cost d a b C) (hd : Best 𝓑 cost d a b D)
    (surplus : d D x < d C x) :
    ∃ j, fuse d a b C j < fuse d a b D j ∧ ∃ C' ∈ 𝓑, ∃ D' ∈ 𝓑,
      Step (fuse d a b C) (fuse d a b C') (toIndex a b x) j ∧
      Step (fuse d a b D) (fuse d a b D') j (toIndex a b x) ∧
      cost C' + cost D' ≤ cost C + cost D := by
  obtain ⟨y,neg,R,hr,S,hs,u,v,price⟩ := pr C hc.mem D hd.mem x surplus
  have cu := lift_step ne u
  have dv := lift_step ne v
  by_cases good : fuse d a b C (toIndex a b y) < fuse d a b D (toIndex a b y)
  · exact ⟨_,good,R,hr,S,hs,cu,dv,price⟩
  obtain ⟨z,pair,pos,one⟩ := remaining ne (small C hc.mem) (small D hd.mem) neg good
  have xy : x ≠ y := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  have yb : toIndex a b y = b := (fiber ne y).mpr (pair.imp And.left And.left)
  have zb : toIndex a b z = b := (fiber ne z).mpr (pair.symm.imp And.right And.right)
  have xb : toIndex a b x ≠ b := fun eq => hc.visible hd ne xy hr hs u v price (eq.trans yb.symm)
  have xz : x ≠ z := fun eq => xb (eq ▸ zb)
  have pos' : d S z < d R z := by
    rwa [u.away xz.symm yz.symm,v.away yz.symm xz.symm]
  have pos'' : d S y < d R y := by
    have := u.incoming xy.symm
    have := v.out xy.symm
    omega
  obtain ⟨w,neg',C',m,D',n,u',v',price'⟩ := pr R hr S hs z pos'
  have yw : y ≠ w := by rintro rfl; omega
  have zw : z ≠ w := by rintro rfl; omega
  have wb : toIndex a b w ≠ b := by
    intro h
    rcases (fiber ne w).mp h with ha|hb <;> rcases pair with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      first | exact yw (h1.trans (by first | exact ha.symm | exact hb.symm))
            | exact zw (h2.trans (by first | exact ha.symm | exact hb.symm))
  have cu' := lift_step ne u'
  have dv' := lift_step ne v'
  rw [yb] at cu dv
  rw [zb] at cu' dv'
  have fwd := cu.join cu'
  have rev : Step (fuse d a b D) (fuse d a b D') (toIndex a b w) (toIndex a b x) := by
    intro k
    have h := dv k
    have h' := dv' k
    omega
  have pay := price'.trans price
  have dist : toIndex a b x ≠ toIndex a b w := by
    intro eq
    rw [eq] at fwd rev
    have total := (u'.balance v' a).trans (u.balance v a)
    have same := hc.closed hd m n fwd rev pay total
    rcases pair with ⟨ha,_⟩|⟨_,ha⟩
    · have e := u.incoming xy.symm
      have e' := u'.away yz yw
      rw [ha] at e e'
      omega
    · have e := u.away xz.symm yz.symm
      have e' := u'.out zw
      rw [ha] at e e'
      omega
  have wx : w ≠ x := fun eq => dist (congrArg (toIndex a b) eq.symm)
  refine ⟨_,?_,C',m,D',n,fwd,rev,pay⟩
  rw [original wb,original wb]
  rwa [u.away wx yw.symm,v.away yw.symm wx] at neg'

end EF.Fusion
