import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open MvPolynomial

def degree {ι : Type} (β : ι →₀ ℕ) : ℕ := β.sum fun _ k => k

theorem isHomogeneous {ι : Type} {A S : Type u} [CommRing A] [CommRing S] (ψ : A →+* S) (F : MvPolynomial ι A)
    (K : ℕ) (hK : ∀ β ∈ F.support, degree β ≤ K) (z : ι → S) (e : S) :
    ∑ β ∈ F.support, ψ (F.coeff β) * (β.prod fun i k => (z i * e) ^ k) * e ^ (K - degree β) =
      e ^ K * eval₂ ψ z F := by
  rw [eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finsupp.prod, Finset.prod_congr rfl (fun i _ => mul_pow (z i) e (β i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have h1 : ∑ i ∈ β.support, β i = degree β := rfl
  rw [h1]
  calc ψ (F.coeff β) * ((∏ i ∈ β.support, z i ^ β i) * e ^ degree β) * e ^ (K - degree β)
      = ψ (F.coeff β) * (∏ i ∈ β.support, z i ^ β i) * (e ^ degree β * e ^ (K - degree β)) := by ring
    _ = e ^ K * (ψ (F.coeff β) * ∏ i ∈ β.support, z i ^ β i) := by
        rw [← pow_add, Nat.add_sub_cancel' (hK β hβ)]; ring

theorem exists_transfer_rat {L T : Type u} [CommRing L] [Field T] {Z ι : Type} {Γ' : Type u}
    (U : Ultrafilter Γ') (evZ : Γ' → MvPolynomial Z L →+* L) (Ev : MvPolynomial Z L →+* T)
    (hT : ∀ H, (∀ᶠ g in (U : Filter Γ'), evZ g H = 0) → Ev H = 0)
    (dd : MvPolynomial Z L) (hEd : Ev dd ≠ 0) (aa : ι → MvPolynomial Z L) (Av : Γ' → ι → L)
    (hA : ∀ᶠ g in (U : Filter Γ'), ∀ i, Av g i * evZ g dd = evZ g (aa i))
    (F : MvPolynomial ι (MvPolynomial Z L))
    (hF : ∀ᶠ g in (U : Filter Γ'), eval₂ (evZ g) (Av g) F = 0) :
    eval₂ Ev (fun i => Ev (aa i) / Ev dd) F = 0 := by
  set K := F.totalDegree
  have hK : ∀ β ∈ F.support, degree β ≤ K := fun β hβ => le_totalDegree hβ
  set H : MvPolynomial Z L :=
    ∑ β ∈ F.support, F.coeff β * (β.prod fun i k => (aa i) ^ k) * dd ^ (K - degree β)
  have hH : Ev H = 0 := by
    apply hT
    filter_upwards [hA, hF] with g hg1 hg2
    have h := isHomogeneous (evZ g) F K hK (Av g) (evZ g dd)
    rw [hg2, mul_zero] at h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_mul, map_pow, Finsupp.prod, Finsupp.prod, map_prod]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, hg1 i]
  have h := isHomogeneous Ev F K hK (fun i => Ev (aa i) / Ev dd) (Ev dd)
  have e1 : ∑ β ∈ F.support, Ev (F.coeff β) * (β.prod fun i k => (Ev (aa i) / Ev dd * Ev dd) ^ k) *
      Ev dd ^ (K - degree β) = Ev H := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_mul, map_pow, Finsupp.prod, Finsupp.prod, map_prod]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, div_mul_cancel₀ _ hEd]
  rw [e1, hH] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hEd)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
