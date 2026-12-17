import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationContext
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedSubmoduleForm
open scoped NNReal
universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_mem_eq_uniformizerForm_mul_of_incl_eq (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (hmax : (L.extendedMaxIdeal S).IsMaximal)
    {f : L.FormField} {c : g.Eb} (hc : g.vE c < 1) {y : K} (hy : y ∈ L.baseChangePoint S)
    (hfy : L.incl f = algebraMap g.Eb K c * y) : ∃ z ∈ S, f = L.uniformizerForm * z := by
  obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime hy
  have hfb : L.incl f * (b : K) = algebraMap g.Eb K c * (a : K) := by rw [hfy, mul_assoc, hab]
  obtain ⟨n1, c1, s1, hc1, hs1, hbr⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S b.2
  obtain ⟨n2, c2, s2, hc2, hs2, har⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S a.2
  let C : Fin (n1 + n2) → g.Eb := Fin.append c1 (fun i => c * c2 i)
  have hC : ∀ i, g.vE (C i) ≤ 1 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [C] using hc1 i
    | right i =>
      simp only [C, Fin.append_right, map_mul]
      exact mul_le_one' hc.le (hc2 i)
  obtain ⟨m, e, a', α, he0, hele, hind, ha, hα, hcd, hdec⟩ := L.exists_sum_eq_sum_linearIndepOverLevelField integersSplitOverLevelIntegers C hC
  have hO : L.integerImage ⊆ S := by
    intro y hy
    obtain ⟨c', rfl⟩ := (L.mem_integerImage_iff y).1 hy
    exact S.algebraMap_mem c'
  have hαS : ∀ i j, α i j ∈ S := fun i j => hO (L.mem_integerImage_of_inclusion_eq_algebraMap (ha i j) (hα i j))
  let t1 : Fin (n1 + n2) → L.FormField := Fin.append s1 (fun _ => 0)
  let t2 : Fin (n1 + n2) → L.FormField := Fin.append (fun _ => 0) s2
  let β : Fin (m + 1) → L.FormField := fun j => ∑ i, α i j * t1 i
  let γ : Fin (m + 1) → L.FormField := fun j => ∑ i, α i j * t2 i
  have hbB : (b : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (β j) := by
    rw [← hdec, Fin.sum_univ_add, hbr]; simp [C, t1]
  have haA : algebraMap g.Eb K c * (a : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (γ j) := by
    rw [← hdec, Fin.sum_univ_add, har]; simp [C, t2, Finset.mul_sum, map_mul, mul_assoc]
  have hβS : ∀ j, β j ∈ S := fun j => by
    refine Subalgebra.sum_mem _ fun i _ => S.mul_mem (hαS i j) ?_
    induction i using Fin.addCases with
    | left i => simpa [t1] using hs1 i
    | right i => simpa [t1] using S.zero_mem
  have hy0 := linearIndepOverFieldFormOfLevelField kk g K L (m + 1) e (fun j => f * β j - γ j) hind (by
    have : ∑ j, algebraMap g.Eb K (e j) * L.incl (f * β j - γ j) =
        L.incl f * (b : K) - algebraMap g.Eb K c * (a : K) := by
      rw [haA, hbB, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_sub, map_mul]; ring
    rw [this, hfb, sub_self])
  choose r hrE hr1 hr using fun j => g.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one (e j) (hele j)
  have hr1' : ∀ j, g.vE (r j) ≤ 1 := fun j => by rcases hr1 j with h | h <;> simp [h]
  let ρ' : Fin (m + 1) → L.FormField := fun j => algebraMap L.E L.FormField ⟨r j, L.le (hrE j)⟩
  have hρS : ∀ j, ρ' j ∈ S := fun j => S.algebraMap_mem (⟨⟨r j, L.le (hrE j)⟩, hr1' j⟩ : L.valuation.integer)
  have hρi : ∀ j, L.incl (ρ' j) = algebraMap g.Eb K (r j) := fun j => L.compat ⟨r j, L.le (hrE j)⟩
  have hβ'S : (∑ j, ρ' j * β j) ∈ S := Subalgebra.sum_mem _ fun j _ => S.mul_mem (hρS j) (hβS j)
  have hdiff : b - ⟨L.incl (∑ j, ρ' j * β j), L.inclusion_mem_baseChangeSubalgebra S hβ'S⟩ =
      ∑ j, (⟨algebraMap g.Eb K (e j - r j), L.algebraMap_mem_baseChangeSubalgebra S (hr j).le⟩ : L.baseChangeSubalgebra S) *
        ⟨L.incl (β j), L.inclusion_mem_baseChangeSubalgebra S (hβS j)⟩ := by
    apply Subtype.ext
    push_cast
    rw [hbB]
    simp only [map_sum, map_mul, hρi, sub_mul, Finset.sum_sub_distrib]
  have hdn : b - ⟨L.incl (∑ j, ρ' j * β j), L.inclusion_mem_baseChangeSubalgebra S hβ'S⟩ ∈ L.extendedMaxIdeal S := by
    rw [hdiff]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaxIdeal S (hr j))
  have hβU : (∑ j, ρ' j * β j) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := fun hn =>
    hb (by simpa using (L.extendedMaxIdeal S).add_mem hdn (L.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn S hn))
  obtain ⟨hβ0, hβi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn S hβ'S hβU
  have hκ : ∀ i, ∃ w ∈ S, (∑ j, ρ' j * α i j) * t2 i = L.uniformizerForm * w := fun i => by
    induction i using Fin.addCases with
    | left i => exact ⟨0, S.zero_mem, by simp [t2]⟩
    | right i =>
      let κ : g.Eb := ∑ j, r j * a' (Fin.natAdd n1 i) j
      have hκE : κ ∈ L.E := Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (L.le (hrE j)) (ha _ j).1
      have hκeq : κ = C (Fin.natAdd n1 i) - ∑ j, a' (Fin.natAdd n1 i) j * (e j - r j) := by
        rw [hcd (Fin.natAdd n1 i)]
        simp only [κ, mul_sub, Finset.sum_sub_distrib]
        rw [sub_sub_cancel]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hκlt : g.vE κ < 1 := by
        rw [hκeq]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
        · simp only [C, Fin.append_right, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' (hc2 i)) hc
        · refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha _ j).2) (hr j)
      obtain ⟨yy, hyyE, hyy1, hyy⟩ := L.unif κ hκE hκlt
      refine ⟨algebraMap L.E L.FormField ⟨yy, hyyE⟩ * s2 i,
        S.mul_mem (S.algebraMap_mem (⟨⟨yy, hyyE⟩, hyy1⟩ : L.valuation.integer)) (hs2 i), ?_⟩
      simp only [t2, Fin.append_right]
      rw [← mul_assoc]
      congr 1
      apply L.incl.injective
      rw [map_mul, FunctionFieldFormOver.inclusion_uniformizerForm, L.compat ⟨yy, hyyE⟩, map_sum]
      simp only [map_mul, hρi, hα]
      rw [← map_mul, ← hyy]
      simp only [κ, map_sum, map_mul]
  choose w hwS hw using hκ
  have hfβ : f * (∑ j, ρ' j * β j) = L.uniformizerForm * ∑ i, w i := by
    have h1 : f * (∑ j, ρ' j * β j) = ∑ j, ρ' j * γ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← sub_eq_zero.1 (hy0 j)]; ring
    rw [h1]
    simp only [γ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨(∑ j, ρ' j * β j)⁻¹ * ∑ i, w i, S.mul_mem hβi (Subalgebra.sum_mem _ fun i _ => hwS i), ?_⟩
  calc f = (∑ j, ρ' j * β j)⁻¹ * (f * (∑ j, ρ' j * β j)) := by field_simp
    _ = _ := by rw [hfβ]; ring

theorem not_pow_eq_unit_mul_uniformizerForm (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) (R₀ : Subalgebra g.vE.integer K)
    (hR₀ : R₀ = L.baseChangePoint ξ) (hdn : L.restrictSubalgebra R₀ = ξ) (hN : ∀ x : K, IsIntegral R₀ x → x ∈ R₀)
    (hmax : (L.extendedMaxIdeal ξ).IsMaximal) (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) {k : ℕ} (hk : 2 ≤ k) {f u : L.FormField}
    (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ u) (hf : f ^ k = u * L.uniformizerForm) : False := by
  have : IsAlgClosed g.Eb := g.ground.1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq L.ϖ (by omega : 0 < k)
  have ht0 : t ≠ 0 := by rintro rfl; exact L.ne (by rw [← ht, zero_pow (by omega)])
  have htlt : g.vE t < 1 := by
    by_contra hle
    push Not at hle
    have : 1 ≤ g.vE t ^ k := one_le_pow₀ hle
    rw [← map_pow, ht] at this
    exact absurd L.lt (not_lt.2 this)
  have hpi : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := FunctionFieldFormOver.inclusion_uniformizerForm L
  have huR : L.incl u ∈ R₀ := by
    have : u ∈ L.restrictSubalgebra R₀ := hdn ▸ hu.1
    exact this
  set y : K := L.incl f / algebraMap g.Eb K t with hydef
  have htK : algebraMap g.Eb K t ≠ 0 := (map_ne_zero _).2 ht0
  have hyk : y ^ k = L.incl u := by
    rw [hydef, div_pow, ← map_pow, ← map_pow, hf, map_mul, hpi, ht, mul_div_assoc, div_self ((map_ne_zero _).2 L.ne), mul_one]
  have hyI : IsIntegral R₀ y := by
    refine ⟨Polynomial.X ^ k - Polynomial.C (⟨L.incl u, huR⟩ : R₀), Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    simp [Polynomial.eval₂_sub, hyk]
  have hyR : y ∈ L.baseChangePoint ξ := hR₀ ▸ hN y hyI
  obtain ⟨z, hz, hfz⟩ := exists_mem_eq_uniformizerForm_mul_of_incl_eq L ξ hmax htlt hyR (by rw [hydef]; field_simp)
  have hpi0 : L.uniformizerForm ≠ 0 := fun h => by
    have := congrArg L.incl h
    rw [hpi, map_zero] at this
    exact L.ne ((map_eq_zero_iff _ (algebraMap g.Eb K).injective).1 this)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hu0 : u ≠ 0 := hu.2.1
  have h3 : L.uniformizerForm * (L.uniformizerForm * (L.uniformizerForm ^ j * z ^ (j + 2)) - u) = 0 := by
    rw [hfz] at hf
    linear_combination hf
  have h4 : L.uniformizerForm * (L.uniformizerForm ^ j * z ^ (j + 2)) = u :=
    sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hpi0)
  have hrel : L.uniformizerForm * (L.uniformizerForm ^ j * z ^ (j + 2) * u⁻¹) = 1 := by
    rw [← mul_assoc, h4, mul_inv_cancel₀ hu0]
  have hinv : L.uniformizerForm⁻¹ ∈ ξ := by
    rw [← eq_inv_of_mul_eq_one_right hrel]
    exact ξ.mul_mem (ξ.mul_mem (ξ.pow_mem hv.1 _) (ξ.pow_mem hz _)) hu.2.2
  exact hv.2 ⟨hv.1, hpi0, hinv⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
