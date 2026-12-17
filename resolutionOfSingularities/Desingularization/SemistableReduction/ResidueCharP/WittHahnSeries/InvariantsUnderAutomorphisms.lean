import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericalCompletenessDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace SeriesNorm

open MvPolynomial in
theorem exists_ringEquiv_extending_mvPolynomial {E K : Type u} [Field E] [Field K] [Algebra E K] [IsAlgClosed K] {ι : Type u} (v : ι → K)
    (hv : IsTranscendenceBasis E v) (τ : MvPolynomial ι E ≃+* MvPolynomial ι E) :
    ∃ σ : K ≃+* K, ∀ q : MvPolynomial ι E, σ (aeval v q) = aeval v (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  refine ⟨IsAlgClosure.equivOfEquiv K K
    (hv.1.aevalEquiv.symm.toRingEquiv.trans (τ.trans hv.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hv.1.algebraMap_aevalEquiv q, IsAlgClosure.equivOfEquiv_algebraMap, ← hv.1.algebraMap_aevalEquiv (τ q)]
  simp

open MvPolynomial in
noncomputable def translateVars {E : Type u} [Field E] {ι : Type u} (c : ι → E) : MvPolynomial ι E ≃ₐ[E] MvPolynomial ι E :=
  AlgEquiv.ofAlgHom (aeval fun b => X b + MvPolynomial.C (c b)) (aeval fun b => X b - MvPolynomial.C (c b))
    (by ext b; simp) (by ext b; simp)

open MvPolynomial in
theorem mem_range_algebraMap_of_forall_ringEquiv_apply_eq {E K : Type u} [Field E] [PerfectField E] [Field K] [Algebra E K] [IsAlgClosed K] (a : K)
    (h : ∀ σ : K ≃+* K, (∀ r : E, σ (algebraMap E K r) = algebraMap E K r) → σ a = a) : a ∈ Set.range (algebraMap E K) := by
  classical
  by_cases ha : IsAlgebraic E a
  · have haL : a ∈ algebraicClosure E K := mem_algebraicClosure_iff.2 ha
    have hG : IsGalois E (algebraicClosure E K) := IsGalois.mk
    have : (⟨a, haL⟩ : algebraicClosure E K) ∈ Set.range (algebraMap E (algebraicClosure E K)) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro f
      obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' (algebraicClosure E K) K
      obtain ⟨σ, hσ⟩ := exists_ringEquiv_extending_mvPolynomial v hv (MvPolynomial.mapEquiv ι f.toRingEquiv)
      have hC : ∀ z : algebraicClosure E K, σ (z : K) = (f z : K) := fun z => by
        have := hσ (MvPolynomial.C z)
        simpa using this
      have := h σ (fun r => by
        have h1 := hC (algebraMap E (algebraicClosure E K) r)
        rw [f.commutes] at h1
        exact h1)
      exact Subtype.ext ((hC ⟨a, haL⟩).symm.trans this)
    obtain ⟨r, hr⟩ := this
    exact ⟨r, congrArg Subtype.val hr⟩
  · exfalso
    have hs : AlgebraicIndepOn E id ({a} : Set K) := algebraicIndependent_unique_type_iff.2 ha
    obtain ⟨t, hat, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_extending_mvPolynomial _ ht (translateVars fun _ => (1 : E)).toRingEquiv
    have h1 := h σ (fun r => by
      have := hσ (MvPolynomial.C r)
      simpa [translateVars] using this)
    have h2 := hσ (X ⟨a, hat rfl⟩)
    simp [translateVars, h1] at h2

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.memIffInvariantUnderAutOver : MemIffInvariantUnderAutOver.{u} := by
  intro p e κ _ _ _ A hA x
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero κ p with hp | hp
    · exact hp
    · exfalso
      obtain ⟨b, -, hb⟩ := hA 0 A.zero_mem
      rw [hp, pow_zero] at hb
      exact one_ne_zero hb
  have : Fact p.Prime := ⟨hp⟩
  have : CharP A p := (RingHom.charP_iff A.subtype Subtype.val_injective p).2 inferInstance
  have : PerfectRing A p := PerfectRing.ofSurjective A p fun a => by
    obtain ⟨b, hbA, hba⟩ := hA a a.2
    exact ⟨⟨b, hbA⟩, Subtype.ext (by simpa [frobenius_def] using hba)⟩
  have : PerfectField A := PerfectRing.toPerfectField A p
  constructor
  · intro hx σ hσ
    exact ext fun g => by rw [coeff_map]; exact hσ _ (hx g).1
  · intro H g
    refine ⟨?_, fun _ => AddSubgroup.mem_top g⟩
    obtain ⟨r, hr⟩ := Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.mem_range_algebraMap_of_forall_ringEquiv_apply_eq (E := A) (x.coeff g) (fun σ hσ => by
      have := congrArg (fun y => y.coeff g) (H σ fun a ha => hσ ⟨a, ha⟩)
      simpa using this)
    rw [← hr]; exact r.2

end SeriesNorm
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
