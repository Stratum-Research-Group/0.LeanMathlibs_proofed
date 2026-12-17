import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldRangeAlgebraicIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_sup_adjoin_range (S : Subalgebra vk.integer L) {ι : Type} (v : ι → L) (a : ι) :
    v a ∈ S ⊔ Algebra.adjoin vk.integer (Set.range v) :=
  (le_sup_right : Algebra.adjoin vk.integer (Set.range v) ≤ S ⊔ Algebra.adjoin vk.integer (Set.range v)) (Algebra.subset_adjoin ⟨a, rfl⟩)

theorem comap_mem_spec_of_mem_spec_away (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] L) (R : Subalgebra vk.integer K) {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) {R' : Subalgebra vk.integer L}
    (hR' : R' ∈ spec (away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a))) :
    R'.comap (i.restrictScalars vk.integer) ∈ spec R := by
  obtain ⟨D, hD⟩ : ∃ D, D = R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = ∏ a, v a := ⟨_, rfl⟩
  rw [← hD, ← hmd] at hR'
  have hm : m ∈ D := by
    rw [hmd, hD]; exact prod_mem fun a _ => mem_sup_adjoin_range (R.map (i.restrictScalars vk.integer)) v a
  have hm0 : m ≠ 0 := by rw [hmd]; exact Finset.prod_ne_zero_iff.2 fun a _ => hv.ne_zero a
  obtain ⟨hl', hle, hdiv⟩ := (hB.spec_iff).1 hR'
  have hDa : D ≤ away D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : m⁻¹ ∈ R' := hle (Algebra.subset_adjoin (Or.inr rfl))
  have hS : ∀ x ∈ R.map (i.restrictScalars vk.integer), x ∈ i.fieldRange := by
    rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
  have hSD : ∀ y ∈ R.map (i.restrictScalars vk.integer), y ∈ D := fun y hy => by rw [hD]; exact (le_sup_left : R.map (i.restrictScalars vk.integer) ≤ _) hy
  have hSR : ∀ y ∈ R.map (i.restrictScalars vk.integer), y ∈ R' := fun y hy => hle (hDa (hSD y hy))
  have hvR : ∀ a, v a ∈ R' := fun a => hle (hDa (by
    rw [hD]; exact mem_sup_adjoin_range (R.map (i.restrictScalars vk.integer)) v a))
  rw [hB.spec_iff]
  refine ⟨isLocalSubalgebra_comap i hl', fun r hr => hSR _ ((mem_map_iff i R r).2 hr), fun x hx => ?_⟩
  obtain ⟨c, hc, s, hs, hsu, hxe⟩ := hdiv (i x) hx
  obtain ⟨n1, hn1⟩ := (hB.mem_away hm hm0).1 hc
  obtain ⟨n2, hn2⟩ := (hB.mem_away hm hm0).1 hs
  have hcD : m ^ (n1 + n2) * c ∈ D := by
    rw [pow_add, mul_comm (m ^ n1), mul_assoc]; exact mul_mem (pow_mem hm _) hn1
  have hsD : m ^ (n1 + n2) * s ∈ D := by
    rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hm _) hn2
  rw [hD, ← mem_adjoin_iff_mem_sup, Algebra.adjoin_range_eq_range_aeval] at hcD hsD
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hcD
  obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 hsD
  have hs0 : s ≠ 0 := hsu.2.1
  have key : i x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q := by
    rw [hP, hQ, hxe]; field_simp
  have hU : IsUnitIn R' (m ^ (n1 + n2) * s) := by
    refine ⟨mul_mem (pow_mem (hle (hDa hm)) _) hsu.1, mul_ne_zero (pow_ne_zero _ hm0) hs0, ?_⟩
    rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem hinv _) hsu.2.2
  obtain ⟨d, hd⟩ : ∃ d, IsUnitIn R' ((MvPolynomial.coeff d P : R.map (i.restrictScalars vk.integer)) : L) := by
    by_contra hall
    push Not at hall
    have := aeval_mem_nonunitsIn hB hl' (R.map (i.restrictScalars vk.integer)) v hvR P fun d => ⟨hSR _ (MvPolynomial.coeff d P).2, hall d⟩
    rw [hP] at this
    exact this.2 hU
  have hce := coeff_mul_eq_of_mul_aeval_eq i (R.map (i.restrictScalars vk.integer)) hS v hv (i x) ⟨x, rfl⟩ P Q key d
  obtain ⟨b, hb, hbe⟩ := Subalgebra.mem_map.1 (MvPolynomial.coeff d P).2
  obtain ⟨a, ha, hae⟩ := Subalgebra.mem_map.1 (MvPolynomial.coeff d Q).2
  rw [← hbe, ← hae] at hce
  rw [← hbe] at hd
  have hxb : x * b = a := i.toRingHom.injective (by show i (x * b) = i a; rw [map_mul]; exact hce)
  have hb0 : b ≠ 0 := fun h => hd.2.1 (by rw [h, map_zero])
  exact ⟨a, ha, b, hb, (isUnitIn_comap_iff i R' b).2 hd, by rw [← hxb, mul_div_cancel_right₀ _ hb0]⟩

theorem exists_eq_div_of_adjoin_eq_top (i : K →ₐ[k] L) (R : Subalgebra vk.integer K) (hR : IsFractionSubalgebra R) {ι : Type} (v : ι → L)
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (z : L) :
    ∃ a ∈ (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)), ∃ b ∈ (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)),
      b ≠ 0 ∧ z = a / b := by
  obtain ⟨D, hD⟩ : ∃ D, D = R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) := ⟨_, rfl⟩
  rw [← hD]
  let F : Subfield L := Subfield.closure (D : Set L)
  have hDF : ∀ y ∈ D, y ∈ F := fun y hy => Subfield.subset_closure hy
  have hSD : ∀ y ∈ R.map (i.restrictScalars vk.integer), y ∈ D := fun y hy => by rw [hD]; exact (le_sup_left : R.map (i.restrictScalars vk.integer) ≤ _) hy
  have hk : ∀ c : k, algebraMap k L c ∈ F := fun c => by
    rcases le_total (vk c) 1 with h | h
    · exact hDF _ (show algebraMap k L c ∈ D from D.algebraMap_mem (⟨c, h⟩ : vk.integer))
    · have h' : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
      have := F.inv_mem (hDF _ (show algebraMap k L c⁻¹ ∈ D from D.algebraMap_mem (⟨c⁻¹, h'⟩ : vk.integer)))
      rwa [map_inv₀, inv_inv] at this
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
      show i (a / b) ∈ F
      rw [map_div₀]
      exact div_mem (hDF _ (hSD _ ((mem_map_iff i R a).2 ha))) (hDF _ (hSD _ ((mem_map_iff i R b).2 hb)))
    · exact hDF _ (by rw [hD]; exact mem_sup_adjoin_range (R.map (i.restrictScalars vk.integer)) v a)
  have hz : z ∈ F := hle (by rw [htop]; exact IntermediateField.mem_top)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hcl : Subring.closure (D : Set L) ≤ D.toSubring := Subring.closure_le.2 fun x hx => hx
  by_cases hw0 : w = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
  · exact ⟨y, hcl hy, w, hcl hw, hw0, rfl⟩

theorem adjoin_union_eq_away_of_inv_mem (i : K →ₐ[k] L) (R : Subalgebra vk.integer K) {ι : Type} [Fintype ι] (v : ι → L) (N : ι → ℕ) (g : K)
    (hg : g ∈ R) (hg0 : g ≠ 0) (hgi : g⁻¹ ∈ R) (hv0 : ∀ a, v a ≠ 0) :
    Algebra.adjoin vk.integer ((R.map (i.restrictScalars vk.integer) : Set L) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) =
      away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a) := by
  classical
  have hDa : (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) ≤
      away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmi : (∏ a, v a)⁻¹ ∈ away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a) :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hvD : ∀ a, v a ∈ away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a) := fun a =>
    hDa (mem_sup_adjoin_range (R.map (i.restrictScalars vk.integer)) v a)
  have hvinv : ∀ a, (v a)⁻¹ ∈ away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a) := by
    intro a
    have hP0 : (∏ b ∈ Finset.univ.erase a, v b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => hv0 b
    have e : (v a)⁻¹ = (∏ a, v a)⁻¹ * ∏ b ∈ Finset.univ.erase a, v b := by
      rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a), mul_inv, mul_assoc, inv_mul_cancel₀ hP0,
        mul_one]
    rw [e]
    exact mul_mem hmi (prod_mem fun b _ => hvD b)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hDa ((le_sup_left : R.map (i.restrictScalars vk.integer) ≤ _) hx)
    · exact hvD a
    · show i g ^ N a / v a ∈ _
      rw [div_eq_mul_inv]
      exact mul_mem (pow_mem (hDa ((le_sup_left : R.map (i.restrictScalars vk.integer) ≤ _) ((mem_map_iff i R g).2 hg))) _) (hvinv a)
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · refine (sup_le (fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl hy))) (Algebra.adjoin_le ?_) :
        R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) ≤ _) hx
      rintro _ ⟨a, rfl⟩
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, ← Finset.prod_inv_distrib]
      refine prod_mem fun a _ => ?_
      have hig : i g ≠ 0 := (map_ne_zero i).2 hg0
      have e : (v a)⁻¹ = (i g ^ N a / v a) * (i g⁻¹) ^ N a := by
        rw [map_inv₀, inv_pow, div_eq_mul_inv, mul_comm (i g ^ N a), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hig),
          mul_one]
      have h1 : i g ^ N a / v a ∈ Algebra.adjoin vk.integer ((R.map (i.restrictScalars vk.integer) : Set L) ∪ Set.range v ∪
          Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
      have h2 : i g⁻¹ ∈ Algebra.adjoin vk.integer ((R.map (i.restrictScalars vk.integer) : Set L) ∪ Set.range v ∪
          Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inl (Or.inl ((mem_map_iff i R g⁻¹).2 hgi)))
      rw [e]
      exact mul_mem h1 (pow_mem h2 _)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
