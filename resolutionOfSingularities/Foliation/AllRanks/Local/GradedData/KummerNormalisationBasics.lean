import Foliation.AllRanks.Local.GradedData.KummerStatements
import Foliation.Curves.GlobalStep.KummerGaloisTransitive
import Foliation.Curves.GlobalStep.TransportAlongAutomorphism
import Foliation.Curves.GlobalStep.GaloisConjugateDerivations
import Foliation.Curves.LocalToGlobal.KummerCoverStateAtMaximalIdeal

universe u

namespace Foliation.AllRanks.Local.GradedData

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels Curves.GlobalStep Curves.LocalToGlobal

section base

variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

theorem eq_otv_of_kummerRootData {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L} {Ot : Subalgebra k L}
    (hS : KummerRootData y m G n ζ Ot) : Ot = normalizationInExtension (L := L) y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hOt⟩ := hS
  exact SetLike.coe_injective (hOt.trans (coe_normalizationInExtension y).symm)

theorem root_ne_zero_of_partOfRegularParametersAt {r : ℕ} {n : Fin r → L} {Ot : Subalgebra k L} {M : Ideal Ot} (hW : PartOfRegularParametersAt n Ot M)
    (i : Fin r) : n i ≠ 0 := by
  classical
  obtain ⟨-, -, -, hv2b⟩ := hW
  intro h0
  have hsq : (∑ j, (fun j => if j = i then (1 : L) else 0) j * n j) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt Ot M) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
    exact ⟨0, Ideal.zero_mem _, by simp⟩
  have := hv2b (fun j => if j = i then (1 : L) else 0)
    (fun j => by split_ifs; exacts [(Desingularization.LogRegularModels.localizationAt Ot M).one_mem, (Desingularization.LogRegularModels.localizationAt Ot M).zero_mem]) hsq i
  have h1 : IsNonunitIn ((Desingularization.LogRegularModels.localizationAt Ot M : Subalgebra k L) : Set L) (1 : L) := by simpa using this
  rcases h1 with h | h
  · exact one_ne_zero h
  · exact h (by rw [inv_one]; exact (Desingularization.LogRegularModels.localizationAt Ot M).one_mem)

theorem isGalois_of_kummerRootData {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L} {Ot : Subalgebra k L}
    (hS : KummerRootData y m G n ζ Ot) : IsGalois K L ∧ FiniteDimensional K L := by
  obtain ⟨-, -, -, -, hm, -, hn, hζ, hadj, -⟩ := hS
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact isGalois_finiteDimensional_adjoin_primitiveRoot_radicals hm G n ζ hn hζ hadj

theorem algEquiv_apply_mem_otv (y : Subalgebra k K) (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ normalizationInExtension (L := L) y) :
    σ x ∈ normalizationInExtension (L := L) y :=
  (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algEquiv y σ ((mem_normalizationInExtension_iff y _).1 hx))

def inertiaSubgroup (y : Subalgebra k K) (M : Ideal (normalizationInExtension (L := L) y)) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | InInertiaAt (normalizationInExtension (L := L) y) M σ}
  mul_mem' := by
    intro σ τ hσ hτ x
    obtain ⟨h1, h2⟩ := hτ x
    obtain ⟨h3, h4⟩ := hσ ⟨τ x, h1⟩
    refine ⟨h3, ?_⟩
    have e : (⟨(σ * τ) (x : L), h3⟩ : normalizationInExtension (L := L) y) - x =
        ((⟨σ (τ (x : L)), h3⟩ : normalizationInExtension (L := L) y) - ⟨τ x, h1⟩) + ((⟨τ x, h1⟩ : normalizationInExtension (L := L) y) - x) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, AlgEquiv.mul_apply]
      ring
    rw [e]; exact M.add_mem h4 h2
  one_mem' := by
    intro x
    refine ⟨by simpa using x.2, ?_⟩
    have e : (⟨(1 : L ≃ₐ[K] L) (x : L), by simpa using x.2⟩ : normalizationInExtension (L := L) y) - x = 0 := by
      apply Subtype.ext; simp
    rw [e]; exact M.zero_mem
  inv_mem' := by
    intro σ hσ x
    have hx' : σ⁻¹ (x : L) ∈ normalizationInExtension (L := L) y := algEquiv_apply_mem_otv y σ⁻¹ x.2
    obtain ⟨h1, h2⟩ := hσ ⟨σ⁻¹ x, hx'⟩
    refine ⟨hx', ?_⟩
    have e : (⟨σ⁻¹ (x : L), hx'⟩ : normalizationInExtension (L := L) y) - x =
        -((⟨σ (σ⁻¹ (x : L)), h1⟩ : normalizationInExtension (L := L) y) - ⟨σ⁻¹ x, hx'⟩) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_neg]
      rw [show σ (σ⁻¹ (x : L)) = (x : L) from by rw [AlgEquiv.aut_inv]; exact σ.apply_symm_apply _]
      ring
    rw [e]; exact M.neg_mem h2

theorem mem_inertiaSubgroup {y : Subalgebra k K} {M : Ideal (normalizationInExtension (L := L) y)} {σ : L ≃ₐ[K] L} :
    σ ∈ inertiaSubgroup y M ↔ InInertiaAt (normalizationInExtension (L := L) y) M σ := Iff.rfl

theorem sub_mem_of_inInertiaAt {y : Subalgebra k K} {M : Ideal (normalizationInExtension (L := L) y)} {σ : L ≃ₐ[K] L}
    (hσ : InInertiaAt (normalizationInExtension (L := L) y) M σ) : ∀ x z : normalizationInExtension (L := L) y, (z : L) = σ x → z - x ∈ M := by
  intro x z hz
  obtain ⟨h, hm⟩ := hσ x
  have : z = ⟨σ x, h⟩ := Subtype.ext hz
  rw [this]; exact hm

theorem natCast_inv_mem_subalgebra {m : ℕ} (S : Subalgebra k L) : ((m : ℕ) : L)⁻¹ ∈ S := by
  have e : ((m : ℕ) : L)⁻¹ = algebraMap k L ((m : k))⁻¹ := by rw [map_inv₀, map_natCast]
  rw [e]; exact S.algebraMap_mem _

theorem rootOfUnity_mem_otv (y : Subalgebra k K) {m : ℕ} (hm : 0 < m) {z : L} (hz : z ^ m = 1) :
    z ∈ normalizationInExtension (L := L) y :=
  (mem_normalizationInExtension_iff y z).2 (mem_integralClosureSet_of_pow_eq_one hm y hz)

theorem fixesRootsOfUnity_of_inInertiaAt {y : Subalgebra k K} {m : ℕ} (hm : 0 < m) {M : Ideal (normalizationInExtension (L := L) y)} (hM : M.IsMaximal)
    (σ : L ≃ₐ[K] L) (hσ : InInertiaAt (normalizationInExtension (L := L) y) M σ) : FixesRootsOfUnity m σ := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact fixesRootsOfUnity_of_inertia m hm (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M).toSubring (natCast_inv_mem_subalgebra _)
    (Nat.cast_ne_zero.mpr hm.ne') (fun z hz => Curves.LocalToGlobal.le_localizationAt _ M (rootOfUnity_mem_otv y hm hz)) σ
    (fun x hx => sub_nonunit_of_mem_inertia y M hM.isPrime σ (sub_mem_of_inInertiaAt hσ) x hx)

theorem mem_of_isIntegralOverSubalgebra_of_kummerRootData {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {Ot : Subalgebra k L} (hS : KummerRootData y m G n ζ Ot) {c : K} (h : IsIntegralOverSubalgebra y (algebraMap K L c)) : c ∈ y := by
  obtain ⟨-, -, hic, hfrac, -⟩ := hS
  haveI := hic
  haveI : IsFractionRing y K := IsFractionRing.of_field (R := y) (K := K) (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  obtain ⟨p, hp, hcoef, he⟩ := h
  rw [Polynomial.eval₂_at_apply, map_eq_zero_iff _ (algebraMap K L).injective] at he
  have hl : p ∈ Polynomial.lifts (algebraMap y K) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hcoef j⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  have hci : IsIntegral y c := ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact he⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hci
  rw [← hz]; exact z.2

theorem mem_of_isIntegral_of_kummerRootData {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {Ot : Subalgebra k L} (hS : KummerRootData y m G n ζ Ot) : ∀ c : K, IsIntegral y c → c ∈ y := by
  intro c hc
  obtain ⟨q, hqm, hq⟩ := hc
  refine mem_of_isIntegralOverSubalgebra_of_kummerRootData (L := L) hS ⟨q.map (algebraMap y K), hqm.map _, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (q.coeff j).2
  · rw [Polynomial.eval₂_map, ← Polynomial.hom_eval₂, hq, map_zero]

theorem baseRingInExtension_eq_subalgebraInExtension (y : Subalgebra k K) : baseRingInExtension (L := L) y = subalgebraInExtension (L := L) y := rfl

theorem mem_baseRingInExtension {y : Subalgebra k K} {x : L} : x ∈ baseRingInExtension (L := L) y ↔ ∃ c ∈ y, algebraMap K L c = x := by
  show x ∈ y.map (IsScalarTower.toAlgHom k K L) ↔ _
  rw [Subalgebra.mem_map]; rfl

theorem mem_otv_of_isIntegral {y : Subalgebra k K} {x : L} (hx : IsIntegral (baseRingInExtension (L := L) y) x) : x ∈ normalizationInExtension (L := L) y := by
  show x ∈ (integralClosure (subalgebraInExtension (L := L) y) L).restrictScalars k
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]; exact hx

theorem isIntegral_of_mem_otv {y : Subalgebra k K} {x : L} (hx : x ∈ normalizationInExtension (L := L) y) : IsIntegral (baseRingInExtension (L := L) y) x := by
  have : x ∈ (integralClosure (subalgebraInExtension (L := L) y) L).restrictScalars k := hx
  rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this

theorem normalisationInKummerField_le_otv (y : Subalgebra k K) {r : ℕ} (n : Fin r → L) : normalisationInKummerField y n ≤ normalizationInExtension (L := L) y := fun x hx =>
  mem_otv_of_isIntegral (mem_kummerIntegralClosure.mp hx).2

theorem baseRingInExtension_integrallyClosed_of_kummerRootData {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {Ot : Subalgebra k L} (hS : KummerRootData y m G n ζ Ot) :
    ∀ c : K, IsIntegral (baseRingInExtension (L := L) y) (algebraMap K L c) → algebraMap K L c ∈ baseRingInExtension (L := L) y := by
  intro c hc
  have h := mem_of_isIntegralOverSubalgebra_of_kummerRootData hS ((mem_normalizationInExtension_iff y _).1 (mem_otv_of_isIntegral hc))
  exact mem_baseRingInExtension.2 ⟨c, h, rfl⟩

theorem hyp_of_normalised_partOfRegularParametersAt {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {M : Ideal (normalizationInExtension (L := L) y)} (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (hW : PartOfRegularParametersAt n (normalizationInExtension (L := L) y) M)
    (hnorm : ∀ a ∈ inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M, IsInBaseField (K := K) (laurentMonomial n a)) :
    IsKummerGradingDatum m n (inertiaSubgroup y M) (baseRingInExtension (L := L) y) := by
  obtain ⟨-, -, -, -, hm, -, hn, -, -, -⟩ := hS
  exact
    { one_le := hm
      ne_zero := root_ne_zero_of_partOfRegularParametersAt hW
      pow_mem_range := fun i => ⟨G i, hn i⟩
      fixesRootsOfUnity := fun σ hσ => fixesRootsOfUnity_of_inInertiaAt hm hW.1 σ hσ
      kummerMonomial_mem_range := fun a ha => hnorm a (fun σ hσ => ha σ hσ)
      subset_range_algebraMap := fun x hx => by
        obtain ⟨c, -, rfl⟩ := mem_baseRingInExtension.1 hx
        exact ⟨c, rfl⟩ }

theorem isInertiaOverring_of_partOfRegularParametersAt {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {M : Ideal (normalizationInExtension (L := L) y)} (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (hW : PartOfRegularParametersAt n (normalizationInExtension (L := L) y) M) :
    IsInertiaOverring m (inertiaSubgroup y M) (baseRingInExtension (L := L) y) n (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M) := by
  obtain ⟨-, -, -, -, hm, -, -, -, -, -⟩ := hS
  exact
    { kummerIntegralClosure_le := fun x hx => Curves.LocalToGlobal.le_localizationAt _ M (normalisationInKummerField_le_otv y n hx)
      hμ := fun z hz => Curves.LocalToGlobal.le_localizationAt _ M (rootOfUnity_mem_otv y hm hz)
      inertia_sub_hasNoInverseIn := fun σ hσ x hx => sub_nonunit_of_mem_inertia y M hW.1.isPrime σ (sub_mem_of_inInertiaAt hσ) x hx }

theorem mem_inertiaInvariantExponents_iff_subgroup {y : Subalgebra k K} {r : ℕ} {n : Fin r → L} {M : Ideal (normalizationInExtension (L := L) y)}
    (hn0 : ∀ i, n i ≠ 0) (a : Fin r → ℤ) :
    a ∈ kummerCharacterKernel hn0 (inertiaSubgroup y M) ↔ a ∈ inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M := Iff.rfl

theorem galois_transitive_on_localizationAt {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (M M' : Ideal (normalizationInExtension (L := L) y)) (hM : M.IsMaximal)
    (hM' : M'.IsMaximal) : ∃ σ : L ≃ₐ[K] L,
      ∀ z, z ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M' ↔ σ.symm z ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M := by
  obtain ⟨hGal, hFin⟩ := isGalois_of_kummerRootData hS
  have hint := mem_of_isIntegral_of_kummerRootData hS
  obtain ⟨hloc, -⟩ := hS
  haveI := hloc
  haveI := hM
  haveI := hM'
  have hOt' : ((normalizationInExtension (L := L) y : Subalgebra k L) : Set L) = integralClosureSet (L := L) y := coe_normalizationInExtension y
  have hmemOt : ∀ x : L, x ∈ normalizationInExtension (L := L) y ↔ x ∈ integralClosureSet (L := L) y := fun x =>
    mem_integralClosureSubalgebra_iff y _ hOt'
  obtain ⟨σ, hσ⟩ := exists_galois_conj_maximalIdeal_integralClosure y (normalizationInExtension (L := L) y) hOt' hint M M'
  refine ⟨σ, localizationAt_transport_mem_iff (σ.restrictScalars k) (fun x => ?_) hσ⟩
  constructor
  · intro hx
    exact (hmemOt _).2 (algEquiv_mem_integralClosureSet y σ.symm ((hmemOt x).1 hx))
  · intro hx
    have := (hmemOt _).2 (algEquiv_mem_integralClosureSet y σ ((hmemOt _).1 hx))
    rwa [show σ ((σ.restrictScalars k).symm x) = x from σ.apply_symm_apply x] at this

end base

end Foliation.AllRanks.Local.GradedData
