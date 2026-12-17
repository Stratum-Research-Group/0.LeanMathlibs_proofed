import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TraceOnStratumMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
universe u

theorem sncOfTraceOnStratum_of_regularParameterProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hS : RegularParameterProperties k) : SncOfTraceOnStratum k := by
  classical
  intro K K' _ _ _ _ ξ R ρ πR C φ hR hξ hρ hsnc hgen hφR hφu hπ hface
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_isEssentiallyFiniteType hR
  have he := (hS.mem C hR hsnc).1
  let A : Finset (Fin C.r) := Finset.univ.filter (fun i => (C.e i : K) ∈ nonUnitsIn ξ)
  have hA : ∀ i, i ∈ A ↔ (C.e i : K) ∈ nonUnitsIn ξ := fun i => by simp [A]
  have hclA := closureIdeal_eq_spanIn_baseUnits_of_nonUnitsIn hS C hR hsnc hξ A hA hgen
  have hset : nonUnitsIn ξ ∩ Set.range (fun i => (C.e i : K)) =
      (fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑(∅ : Finset (Fin C.c)) := by
    ext w; constructor
    · rintro ⟨hN, i, rfl⟩; left; exact ⟨i, (hA i).2 hN, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨l, hl, -⟩)
      · exact ⟨(hA i).1 hi, i, rfl⟩
      · simp at hl
  obtain ⟨a, ha, ha0, hapos⟩ := exists_exponents_isUnitIn_div_prod_baseUnits_pow hS C hR hsnc hξ A hA hclA hφR hφu hπ hface
  let u : Fin C.r → ξ := fun i => ⟨C.e i, hRξ (he i).1⟩
  have hAu : ∀ i, i ∉ A → IsUnitIn ξ (C.e i) := fun i hi => by
    by_contra hn; exact hi ((hA i).2 ⟨hRξ (he i).1, hn⟩)
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => (C.e i).ne_zero
  have hE0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hwR : (φ : K) / (∏ i, (C.e i : K) ^ a i) ∈ R := ha.1
  let wξ : ξ := ⟨(φ : K) / (∏ i, (C.e i : K) ^ a i), hRξ hwR⟩
  have hφK : (φ : K) = (φ : K) / (∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by field_simp
  have hφeq : φ = wξ * ∏ i, u i ^ a i := by
    apply Subtype.ext; push_cast; exact hφK
  have hAone : ∀ (M : Type u) [CommMonoid M] (f : Fin C.r → M), ∏ i ∈ A, f i ^ a i = 1 := fun M _ f =>
    Finset.prod_eq_one fun i hi => by rw [ha0 i hi, pow_zero]
  have hρφ : ρ φ = ρ wξ * ∏ i ∈ Aᶜ, ρ (u i) ^ a i := by
    rw [hφeq, map_mul, map_prod]; congr 1; simp only [map_pow]
    rw [← Finset.prod_compl_mul_prod A, hAone, mul_one]
  have hwu : IsUnitIn (residueImage ρ R) (ρ wξ) := isUnitIn_restrictResidue hρ hRξ ⟨_, hwR⟩ ha
  have huS : ∀ i, ρ (u i) ∈ residueImage ρ R := fun i => restrictResidue_mem_residueImage hRξ ⟨C.e i, (he i).1⟩
  have hrad : radicalIn (residueImage ρ R) {ρ φ} = radicalIn (residueImage ρ R) {∏ i ∈ Aᶜ, ρ (u i)} := by
    apply radicalIn_singleton_eq_of_mem
    · refine ⟨?_, 1, mem_spanIn_singleton_iff.2 ⟨ρ wξ * ∏ i ∈ Aᶜ, ρ (u i) ^ (a i - 1), ?_, ?_⟩⟩
      · rw [hρφ]
        exact Subalgebra.mul_mem _ hwu.1 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (huS i) _)
      · exact Subalgebra.mul_mem _ hwu.1 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (huS i) _)
      · rw [pow_one, hρφ, mul_assoc,
          prod_pow_eq_prod_pow_sub_mul_prod_pow Aᶜ (fun i => ρ (u i)) (fun _ => 1) a (fun i hi => hapos i (Finset.mem_compl.1 hi))]
        simp
    · refine ⟨Subalgebra.prod_mem _ fun i _ => huS i, ∑ i, a i,
        mem_spanIn_singleton_iff.2 ⟨(ρ wξ)⁻¹ * ∏ i ∈ Aᶜ, ρ (u i) ^ ((∑ j, a j) - a i), ?_, ?_⟩⟩
      · exact Subalgebra.mul_mem _ hwu.2.2 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (huS i) _)
      · rw [hρφ, ← Finset.prod_pow, prod_pow_eq_prod_pow_sub_mul_prod_pow Aᶜ (fun i => ρ (u i)) a (fun _ => ∑ j, a j)
          (fun i _ => Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))]
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hwu.2.1, one_mul]
  obtain ⟨-, C', σ, hC', hσi, hσr, hC'e⟩ :=
    trdeg_eq_and_exists_logCoordinates_residueImage hS C hR hsnc hξ hρ A ∅ hclA hAu {ρ φ} u (fun i => rfl) hrad
  have hE := isEssentiallyFiniteType_residueImage hR hξ hρ
  refine ⟨by rw [hset]; exact hclA, hS.normal C' hE hC', ⟨C', hC'⟩, ?_⟩
  intro m' hm'
  obtain ⟨hm'S, hm'0, hm'rad⟩ := hm'
  obtain ⟨β, hβ⟩ := hS.mono C' hE hC' m' hm'S hm'0 hm'rad
  obtain ⟨g, hg⟩ := (mem_residueImage_iff hRξ).1 hβ.1
  have hgu : IsUnitIn R (g : K) := isUnitIn_of_isUnitIn_restrictResidue hRl hρ hRξ g (by rw [hg]; exact hβ)
  have hmR : (g : K) * ∏ j, (C.e (σ j) : K) ^ β j ∈ R :=
    R.mul_mem g.2 (R.prod_mem fun j _ => R.pow_mem (he _).1 _)
  have himg : Finset.univ.image σ = Aᶜ := by
    apply Finset.coe_injective; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hσr]
  have hre : ∀ f : Fin C.r → K, ∏ i ∈ Aᶜ, f i = ∏ j, f (σ j) := fun f => by
    rw [← himg, Finset.prod_image (fun x _ y _ h => hσi h)]
  refine ⟨⟨_, hRξ hmR⟩, hmR, ?_, ?_, ?_⟩
  · exact mul_ne_zero hgu.2.1 (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (he0 _))
  · refine hπ.trans (radicalIn_singleton_subset_of_mem ⟨hφR, ∑ j, β j, mem_spanIn_singleton_iff.2 ⟨(φ / ∏ i, (C.e i : K) ^ a i) ^ (∑ j, β j) *
      (g : K)⁻¹ * ∏ j, (C.e (σ j) : K) ^ ((∑ j, β j) * a (σ j) - β j), ?_, ?_⟩⟩)
    · exact R.mul_mem (R.mul_mem (R.pow_mem hwR _) hgu.2.2) (R.prod_mem fun j _ => R.pow_mem (he _).1 _)
    · have hq : ∀ j, β j ≤ (∑ j, β j) * a (σ j) := fun j => by
        have h1 := Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
        have h2 := hapos (σ j) (by
          have : σ j ∈ (↑Aᶜ : Set (Fin C.r)) := by rw [← hσr]; exact ⟨j, rfl⟩
          exact Finset.mem_compl.1 this)
        nlinarith
      have h3 : (φ : K) ^ (∑ j, β j) = (φ / ∏ i, (C.e i : K) ^ a i) ^ (∑ j, β j) *
          ∏ j, (C.e (σ j) : K) ^ ((∑ j, β j) * a (σ j)) := by
        have hsplit : ∏ x, ((C.e x : K) ^ a x) ^ (∑ j, β j) = ∏ j, (C.e (σ j) : K) ^ ((∑ j, β j) * a (σ j)) := by
          rw [← Finset.prod_compl_mul_prod A,
            Finset.prod_eq_one (s := A) (fun i hi => by rw [ha0 i hi, pow_zero, one_pow]), mul_one,
            hre (fun i => ((C.e i : K) ^ a i) ^ (∑ j, β j))]
          apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, mul_comm]
        conv_lhs => rw [hφK]
        rw [mul_pow, ← Finset.prod_pow, hsplit]
      rw [h3, prod_pow_eq_prod_pow_sub_mul_prod_pow Finset.univ (fun j => (C.e (σ j) : K)) β _ (fun j _ => hq j)]
      field_simp [hgu.2.1]
  · have e1 : (⟨(g : K) * ∏ j, (C.e (σ j) : K) ^ β j, hRξ hmR⟩ : ξ) = ⟨g, hRξ g.2⟩ * ∏ j, u (σ j) ^ β j := by
      apply Subtype.ext; push_cast; rfl
    rw [e1, map_mul, map_prod]
    simp only [map_pow, ← hC'e]
    have e2 : ρ ⟨g, hRξ g.2⟩ = m' / ∏ j, (C'.e j : K') ^ β j := hg
    rw [e2]
    have : (∏ j, (C'.e j : K') ^ β j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C'.e j).ne_zero
    field_simp
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
