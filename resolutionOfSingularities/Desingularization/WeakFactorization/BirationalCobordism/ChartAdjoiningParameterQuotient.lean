import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.Regularity
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup

universe u

section
variable {k K L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

private lemma aux_isUnitIn_mul {E : Type u} [Field E] [Algebra k E] {R : Subalgebra k E} {x y : E}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

private lemma aux_isUnitIn_one {E : Type u} [Field E] [Algebra k E] (R : Subalgebra k E) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private def unitsIdeal {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    (φ : E →ₐ[k] E') (R : Subalgebra k E') (B : Subalgebra k E)
    (hR : IsLocalSubalgebra R) (hB : ∀ b ∈ B, φ b ∈ R) : Ideal B where
  carrier := {b | ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (φ (b : E))}
  zero_mem' := by
    intro h
    exact h.2.1 (by simp)
  add_mem' := by
    intro a b ha hb
    show ¬ _
    intro hab
    have e : φ ((a + b : B) : E) = φ a + φ b := by simp
    rw [e] at hab
    have hu0 : φ a + φ b ≠ 0 := hab.2.1
    have hmem : φ a * (φ a + φ b)⁻¹ ∈ R := R.mul_mem (hB a a.2) hab.2.2
    rcases hR _ hmem with h1 | h1
    · apply ha
      have e1 : φ (a : E) = φ a * (φ a + φ b)⁻¹ * (φ a + φ b) := by
        rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
      rw [e1]
      exact aux_isUnitIn_mul h1 hab
    · apply hb
      have e1 : φ (b : E) = (1 - φ a * (φ a + φ b)⁻¹) * (φ a + φ b) := by
        rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one]; ring
      rw [e1]
      exact aux_isUnitIn_mul h1 hab
  smul_mem' := by
    intro c b hb
    show ¬ _
    intro hcb
    have e : φ ((c • b : B) : E) = φ c * φ b := by simp
    rw [e] at hcb
    apply hb
    have hc0 : φ (c : E) ≠ 0 := fun h0 => hcb.2.1 (by rw [h0, zero_mul])
    have hb0 : φ (b : E) ≠ 0 := fun h0 => hcb.2.1 (by rw [h0, mul_zero])
    refine ⟨hB b b.2, hb0, ?_⟩
    have e2 : (φ (b : E))⁻¹ = φ c * (φ c * φ b)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    rw [e2]
    exact R.mul_mem (hB c c.2) hcb.2.2

private lemma mem_unitsIdeal {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    {φ : E →ₐ[k] E'} {R : Subalgebra k E'} {B : Subalgebra k E}
    {hR : IsLocalSubalgebra R} {hB : ∀ b ∈ B, φ b ∈ R} {b : B} :
    b ∈ unitsIdeal φ R B hR hB ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (φ (b : E)) := Iff.rfl

private lemma unitsIdeal_isPrime {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    (φ : E →ₐ[k] E') (R : Subalgebra k E') (B : Subalgebra k E)
    (hR : IsLocalSubalgebra R) (hB : ∀ b ∈ B, φ b ∈ R) : (unitsIdeal φ R B hR hB).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : B) ∈ unitsIdeal φ R B hR hB := h ▸ Submodule.mem_top
    rw [mem_unitsIdeal] at h1
    apply h1
    simpa using aux_isUnitIn_one R
  mem_or_mem' := by
    intro a b hab
    by_contra hc
    rw [not_or, mem_unitsIdeal, mem_unitsIdeal, not_not, not_not] at hc
    rw [mem_unitsIdeal] at hab
    apply hab
    have e : φ ((a * b : B) : E) = φ a * φ b := by simp
    rw [e]
    exact aux_isUnitIn_mul hc.1 hc.2

private def fracs {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    (φ : E →ₐ[k] E') (R : Subalgebra k E') (B : Subalgebra k E) : Subalgebra k E where
  carrier := {x | ∃ a ∈ B, ∃ s ∈ B, _root_.Desingularization.LogRegularModels.IsUnitIn R (φ s) ∧ x = a / s}
  mul_mem' := by
    rintro x y ⟨a, ha, s, hs, hsu, rfl⟩ ⟨a', ha', s', hs', hsu', rfl⟩
    exact ⟨a * a', B.mul_mem ha ha', s * s', B.mul_mem hs hs',
      by rw [map_mul]; exact aux_isUnitIn_mul hsu hsu', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro x y ⟨a, ha, s, hs, hsu, rfl⟩ ⟨a', ha', s', hs', hsu', rfl⟩
    have hs0 : s ≠ 0 := fun h0 => hsu.2.1 (by rw [h0, map_zero])
    have hs0' : s' ≠ 0 := fun h0 => hsu'.2.1 (by rw [h0, map_zero])
    exact ⟨a * s' + s * a', B.add_mem (B.mul_mem ha hs') (B.mul_mem hs ha'), s * s', B.mul_mem hs hs',
      by rw [map_mul]; exact aux_isUnitIn_mul hsu hsu', by rw [div_add_div _ _ hs0 hs0']⟩
  algebraMap_mem' := fun r => ⟨algebraMap k E r, B.algebraMap_mem r, 1, B.one_mem,
    by rw [map_one]; exact aux_isUnitIn_one R, by rw [div_one]⟩

private lemma loc_le_fracs {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    (φ : E →ₐ[k] E') (R : Subalgebra k E') (B : Subalgebra k E)
    (hR : IsLocalSubalgebra R) (hB : ∀ b ∈ B, φ b ∈ R) :
    _root_.Desingularization.LogRegularModels.localizationAt B (unitsIdeal φ R B hR hB) ≤ fracs φ R B := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact ⟨x, hx, 1, B.one_mem, by rw [map_one]; exact aux_isUnitIn_one R, by rw [div_one]⟩
  · rw [mem_unitsIdeal, not_not] at hb
    exact ⟨1, B.one_mem, b, b.2, hb, by rw [one_div]⟩

private lemma le_loc {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    (φ : E →ₐ[k] E') (R : Subalgebra k E') (B : Subalgebra k E)
    (hR : IsLocalSubalgebra R) (hB : ∀ b ∈ B, φ b ∈ R) :
    B ≤ _root_.Desingularization.LogRegularModels.localizationAt B (unitsIdeal φ R B hR hB) := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hx)

private lemma loc_map_mem {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    (φ : E →ₐ[k] E') (R : Subalgebra k E') (B : Subalgebra k E)
    (hR : IsLocalSubalgebra R) (hB : ∀ b ∈ B, φ b ∈ R) :
    ∀ x ∈ _root_.Desingularization.LogRegularModels.localizationAt B (unitsIdeal φ R B hR hB), φ x ∈ R := by
  intro x hx
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := loc_le_fracs φ R B hR hB hx
  rw [map_div₀, div_eq_mul_inv]
  exact R.mul_mem (hB a ha) hsu.2.2

private lemma loc_inv_mem {E E' : Type u} [Field E] [Algebra k E] [Field E'] [Algebra k E']
    (φ : E →ₐ[k] E') (R : Subalgebra k E') (B : Subalgebra k E)
    (hR : IsLocalSubalgebra R) (hB : ∀ b ∈ B, φ b ∈ R) :
    ∀ x ∈ _root_.Desingularization.LogRegularModels.localizationAt B (unitsIdeal φ R B hR hB), _root_.Desingularization.LogRegularModels.IsUnitIn R (φ x) →
      x⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt B (unitsIdeal φ R B hR hB) := by
  intro x hx hxu
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := loc_le_fracs φ R B hR hB hx
  have hs0 : s ≠ 0 := fun h0 => hsu.2.1 (by rw [h0, map_zero])
  have hau : _root_.Desingularization.LogRegularModels.IsUnitIn R (φ a) := by
    have e : φ a = φ (a / s) * φ s := by rw [← map_mul, div_mul_cancel₀ _ hs0]
    rw [e]; exact aux_isUnitIn_mul hxu hsu
  have hna : (⟨a, ha⟩ : B) ∉ unitsIdeal φ R B hR hB := by
    rw [mem_unitsIdeal, not_not]; exact hau
  rw [inv_div, div_eq_mul_inv]
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hs))
    (Algebra.subset_adjoin (Or.inr ⟨⟨a, ha⟩, hna, rfl⟩))

private lemma hasMuWeight_div_iff (i : K →ₐ[k] L) (z : L) {g : K} (hg : g ≠ 0) (n : ℤ) (x : L) :
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight i z n x ↔
      Desingularization.SemistableReduction.BallFamilies.HasMuWeight i (z / i g) n x := by
  have hig : i g ≠ 0 := (map_ne_zero _).2 hg
  have hign : i g ^ n ≠ 0 := zpow_ne_zero n hig
  unfold Desingularization.SemistableReduction.BallFamilies.HasMuWeight
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a * g ^ n, ?_⟩
    rw [map_mul, map_zpow₀, div_zpow]
    field_simp
  · rintro ⟨a, rfl⟩
    refine ⟨a / g ^ n, ?_⟩
    rw [map_div₀, map_zpow₀, div_zpow]
    field_simp

theorem exists_chart_adjoin_parameter_div (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R : Subalgebra k L}
    (h : R ∈ blowupOfProduct F.embedding F.gradingElement Y I) (hzi : F.gradingElement⁻¹ ∉ R) {RY : Subalgebra k K} (hRY : RY ∈ Y) (ho : LiesOver F.embedding R RY)
    {g : K} (hg : g ∈ I RY) (hg0 : g ≠ 0) (hzg : F.gradingElement / F.embedding g ∈ R) (hfg : ∀ f ∈ I RY, F.embedding f / F.embedding g ∈ R) :
    ∃ Q : Subalgebra k K, R ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {F.gradingElement / F.embedding g})) := by
  classical
  have hRmem : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y)
      (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
        (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) := h
  have hRloc : IsLocalSubalgebra R := (mem_cobordismBlowup_cases F I hY h).1
  have hRnorm : ∀ x : L, IsIntegral R x → x ∈ R :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIntegrallyClosed
      k L _ _ R hRmem
  have hig0 : F.embedding g ≠ 0 := (map_ne_zero _).2 hg0
  have hgRY : g ∈ RY := ideal_subset_of_isCoherentIdeal I hY hI hRY hg
  have hmapR : ∀ y ∈ RY, F.embedding y ∈ R := fun y hy => ho.1 (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩)
  
  set adj0 : Subalgebra k K := Algebra.adjoin k ((RY : Set K) ∪ (fun f => f / g) '' I RY) with hadj0
  have hadj0R : ∀ a ∈ adj0, F.embedding a ∈ R := by
    have hle : adj0 ≤ R.comap F.embedding := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨f, hf, rfl⟩)
      · exact hmapR x hx
      · show F.embedding (f / g) ∈ R
        rw [map_div₀]; exact hfg f hf
    exact fun a ha => hle ha
  set A0 : Subalgebra k K := _root_.Desingularization.LogRegularModels.normalization adj0 with hA0
  have hA0R : ∀ a ∈ A0, F.embedding a ∈ R := by
    have hle : A0 ≤ R.comap F.embedding := by
      rw [hA0]
      unfold _root_.Desingularization.LogRegularModels.normalization
      refine Algebra.adjoin_le ?_
      intro x hx
      let φ0 : adj0 →+* R := (F.embedding.toRingHom.comp adj0.val.toRingHom).codRestrict R
        (fun y => hadj0R y.1 y.2)
      have hint : IsIntegral R (F.embedding.toRingHom x) :=
        IsIntegral.map_of_comp_eq φ0 F.embedding.toRingHom (by ext y; rfl) hx
      exact hRnorm _ hint
    exact fun a ha => hle ha
  have hadjA0 : adj0 ≤ A0 := by
    intro x hx
    rw [hA0]
    unfold _root_.Desingularization.LogRegularModels.normalization
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := adj0) (x := (⟨x, hx⟩ : adj0)))
  set P0 := unitsIdeal F.embedding R A0 hRloc hA0R with hP0def
  have hP0 : P0.IsPrime := unitsIdeal_isPrime F.embedding R A0 hRloc hA0R
  set Q0 : Subalgebra k K := _root_.Desingularization.LogRegularModels.localizationAt A0 P0 with hQ0def
  have hQ0R : ∀ x ∈ Q0, F.embedding x ∈ R := loc_map_mem F.embedding R A0 hRloc hA0R
  have hQ0inv : ∀ x ∈ Q0, _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding x) → x⁻¹ ∈ Q0 :=
    loc_inv_mem F.embedding R A0 hRloc hA0R
  have hA0Q0 : A0 ≤ Q0 := le_loc F.embedding R A0 hRloc hA0R
  have hRYQ0 : ∀ y ∈ RY, y ∈ Q0 := fun y hy => hA0Q0 (hadjA0 (Algebra.subset_adjoin (Or.inl hy)))
  have hdivQ0 : ∀ f ∈ I RY, f / g ∈ Q0 := fun f hf =>
    hA0Q0 (hadjA0 (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hQ0mem : Q0 ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I := by
    refine ⟨RY, hRY, g, hg, hg0, A0, rfl, ⟨P0, hP0, rfl⟩, fun y hy => hRYQ0 y hy, ?_⟩
    rintro x ⟨hxRY, hxnu⟩
    refine ⟨hRYQ0 x hxRY, ?_⟩
    intro hxu
    have hRu : _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding x) := by
      refine ⟨hmapR x hxRY, (map_ne_zero _).2 hxu.2.1, ?_⟩
      rw [← map_inv₀]; exact hQ0R _ hxu.2.2
    have hnu : F.embedding x ∈ _root_.Desingularization.LogRegularModels.nonUnits (RY.map F.embedding) := by
      refine ⟨Subalgebra.mem_map.2 ⟨x, hxRY, rfl⟩, ?_⟩
      intro hu
      obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hu.2.2
      rw [← map_inv₀] at hyx
      have hyx' : y = x⁻¹ := F.embedding.toRingHom.injective hyx
      exact hxnu ⟨hxRY, (map_ne_zero _).1 hu.2.1, hyx' ▸ hy⟩
    exact (ho.2 hnu).2 hRu
  
  have hadjtop : IntermediateField.adjoin k
      (Set.range F.embedding ∪ {F.gradingElement / F.embedding g}) = ⊤ := by
    have := adjoin_range_coordinate_div_eq_top F hg0
    rwa [Set.range_const] at this
  let F' : GradedExtension k K L := ⟨F.embedding, F.gradingElement / F.embedding g,
    transcendental_coordinate_div F hg0, hadjtop, F.grading,
    fun n x => by rw [F.mem_grading_iff]; exact hasMuWeight_div_iff F.embedding _ hg0 n x⟩
  have hY' : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) :=
    (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationInvariant k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k) hY hI).1
  have hP' := isVariety_product F' hY'
  
  set t : L := F.gradingElement / F.embedding g with ht
  set B : Subalgebra k L := Algebra.adjoin k ((Q0.map F.embedding : Set L) ∪ {t}) with hBdef
  have hBR : ∀ b ∈ B, (AlgHom.id k L) b ∈ R := by
    have hle : B ≤ R := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | hx)
      · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
        exact hQ0R y hy
      · rw [Set.mem_singleton_iff.1 hx]; exact hzg
    exact fun b hb => hle hb
  set p := unitsIdeal (AlgHom.id k L) R B hRloc hBR with hpdef
  have hp : p.IsPrime := unitsIdeal_isPrime (AlgHom.id k L) R B hRloc hBR
  set Rs : Subalgebra k L := _root_.Desingularization.LogRegularModels.localizationAt B p with hRsdef
  have hRsR : ∀ x ∈ Rs, x ∈ R := loc_map_mem (AlgHom.id k L) R B hRloc hBR
  have hRsinv : ∀ x ∈ Rs, _root_.Desingularization.LogRegularModels.IsUnitIn R x → x⁻¹ ∈ Rs := loc_inv_mem (AlgHom.id k L) R B hRloc hBR
  have hBRs : B ≤ Rs := le_loc (AlgHom.id k L) R B hRloc hBR
  have hspec : Rs ∈ _root_.Desingularization.LogRegularModels.spec B := ⟨p, hp, rfl⟩
  have hmapRs : ∀ y ∈ Q0, F.embedding y ∈ Rs := fun y hy =>
    hBRs (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩)))
  have htRs : t ∈ Rs := hBRs (Algebra.subset_adjoin (Or.inr rfl))
  have hlies : LiesOver F.embedding Rs Q0 := by
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hmapRs x hx
    · rintro y ⟨hy, hnu⟩
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
      refine ⟨hmapRs x hx, fun hu => hnu ?_⟩
      have hxinv : x⁻¹ ∈ Q0 := hQ0inv x hx ⟨hRsR _ hu.1, hu.2.1, hRsR _ hu.2.2⟩
      exact ⟨hy, hu.2.1, Subalgebra.mem_map.2 ⟨x⁻¹, hxinv, map_inv₀ _ _⟩⟩
  have hRsP : Rs ∈ productWithProjectiveLine F'.embedding F'.gradingElement (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) :=
    ⟨Q0, hQ0mem, Or.inl hspec, hlies⟩
  have hRsnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal Rs :=
    isNormal_of_mem_isNormalVariety hP' hRsP
  
  obtain ⟨R₀, hR₀, j, hj, hj0, hRN, hdom⟩ := mem_normalizedBlowup_chart_spec hRmem
  have hR₀loc : IsLocalSubalgebra R₀ :=
    isLocalSubalgebra_of_mem_productWithLine F.embedding F.gradingElement Y hR₀
  obtain ⟨RY0, hRY0, hch, hover0⟩ := hR₀
  have hR₀R : R₀ ≤ R := hdom.1
  have hoverR : LiesOver F.embedding R RY0 := ⟨le_trans hover0.1 hdom.1, fun x hx => hdom.2 (hover0.2 hx)⟩
  have hRYeq : RY0 = RY := eq_of_over_of_over F.embedding hY hRloc hRY0 hRY hoverR ho
  rw [hRYeq] at hch hover0
  obtain ⟨P', hP', hR₀eq⟩ : R₀ ∈ _root_.Desingularization.LogRegularModels.spec
      (Algebra.adjoin k ((RY.map F.embedding : Set L) ∪ {F.gradingElement})) := by
    rcases hch with hc | hc
    · exact hc
    · exfalso
      obtain ⟨P', _, hR₀eq⟩ := hc
      apply hzi
      apply hR₀R
      rw [hR₀eq]
      unfold _root_.Desingularization.LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))
  have hzR₀ : F.gradingElement ∈ R₀ := by
    rw [hR₀eq]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))
  have hzRs : F.gradingElement ∈ Rs := by
    have e : F.gradingElement = F.embedding g * t := by rw [ht, mul_div_cancel₀ _ hig0]
    rw [e]; exact Rs.mul_mem (hmapRs g (hRYQ0 g hgRY)) htRs
  have hDle : Algebra.adjoin k ((RY.map F.embedding : Set L) ∪ {F.gradingElement}) ≤ Rs := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · obtain ⟨y', hy', rfl⟩ := Subalgebra.mem_map.1 hy
      exact hmapRs y' (hRYQ0 y' hy')
    · rw [Set.mem_singleton_iff.1 hy]; exact hzRs
  have hR₀Rs : R₀ ≤ Rs := by
    have hinvR₀ : ∀ d : Algebra.adjoin k ((RY.map F.embedding : Set L) ∪ {F.gradingElement}),
        d ∉ P' → (d : L)⁻¹ ∈ R₀ := by
      intro d hd
      rw [hR₀eq]
      unfold _root_.Desingularization.LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inr ⟨d, hd, rfl⟩)
    have hdR₀ : ∀ d : Algebra.adjoin k ((RY.map F.embedding : Set L) ∪ {F.gradingElement}),
        (d : L) ∈ R₀ := by
      intro d
      rw [hR₀eq]
      unfold _root_.Desingularization.LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inl d.2)
    intro x hx
    rw [hR₀eq] at hx
    unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
    revert x
    refine fun x hx => (Algebra.adjoin_le ?_ : _ ≤ Rs) hx
    rintro y (hy | ⟨d, hd, rfl⟩)
    · exact hDle hy
    · by_cases hd0 : (d : L) = 0
      · rw [hd0, inv_zero]; exact Rs.zero_mem
      · exact hRsinv _ (hDle d.2) ⟨hR₀R (hdR₀ d), hd0, hR₀R (hinvR₀ d hd)⟩
  
  have hJ : ∀ f ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
      (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀,
      f ∈ Submodule.span R₀ (homogeneousGenerators F.embedding F.gradingElement Y
        (cobordismIdeals I) Set.univ 1 R₀) := by
    rintro f (⟨_, hf⟩ | ⟨hz, _⟩)
    · exact hf
    · exact absurd hzR₀ hz
  have hK1 : ∀ f ∈ Submodule.span R₀ (homogeneousGenerators F.embedding F.gradingElement Y
      (cobordismIdeals I) Set.univ 1 R₀), f / F.embedding g ∈ Rs := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, -, R1, hR1, hov1, g', hg', rfl⟩ := hx
      have hR1eq : R1 = RY := eq_of_over_of_over F.embedding hY hR₀loc hR1 hRY hov1 hover0
      rw [hR1eq] at hg'
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [cobordismIdeals_zero] at hg'
        have e : F.embedding g' * F.gradingElement ^ ((1 : ℤ) * ((0 : ℕ) : ℤ)) / F.embedding g =
            F.embedding (g' / g) := by simp [map_div₀]
        rw [e]; exact hmapRs _ (hdivQ0 g' hg')
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 ha)
        rw [cobordismIdeals_succ] at hg'
        have e : F.embedding g' * F.gradingElement ^ ((1 : ℤ) * ((m.succ : ℕ) : ℤ)) / F.embedding g =
            F.embedding g' * F.gradingElement ^ m * t := by
          rw [one_mul, zpow_natCast, pow_succ, ← mul_assoc, mul_div_assoc]
        rw [e]
        exact Rs.mul_mem (Rs.mul_mem (hmapRs g' (hRYQ0 g' hg')) (Rs.pow_mem hzRs m)) htRs
    | zero => rw [zero_div]; exact Rs.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact Rs.add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact Rs.mul_mem (hR₀Rs r.2) hx
  have higJ : F.embedding g ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
      (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀ := by
    refine Or.inl ⟨hzR₀, Submodule.subset_span ⟨0, Set.mem_univ _, RY, hRY, hover0, g, ?_, ?_⟩⟩
    · rw [cobordismIdeals_zero]; exact hg
    · simp
  obtain ⟨PN, hPN, hReq⟩ := hRN
  have hNR : ∀ x ∈ _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R₀ : Set L) ∪
      (fun f => f / j) '' gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
        (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀)), x ∈ R := by
    intro x hx
    rw [hReq]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hx)
  have hCN : ∀ x ∈ Algebra.adjoin k ((R₀ : Set L) ∪
      (fun f => f / j) '' gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
        (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀),
      x ∈ _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R₀ : Set L) ∪
      (fun f => f / j) '' gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
        (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀)) := by
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.normalization
    exact Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin k _)))
  have hK2 : j / F.embedding g ∈ Rs := hK1 j (hJ j hj)
  have hK3 : F.embedding g / j ∈ R :=
    hNR _ (hCN _ (Algebra.subset_adjoin (Or.inr ⟨F.embedding g, higJ, rfl⟩)))
  have hK4 : F.embedding g / j ∈ Rs := by
    have := hRsinv _ hK2 ⟨hRsR _ hK2, div_ne_zero hj0 hig0, by rw [inv_div]; exact hK3⟩
    rwa [inv_div] at this
  have hCRs : Algebra.adjoin k ((R₀ : Set L) ∪
      (fun f => f / j) '' gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
        (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀) ≤ Rs := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hR₀Rs hx
    · have e : f / F.embedding g * (F.embedding g / j) = f / j := by
        rw [div_mul_div_comm, mul_comm (F.embedding g) j, ← div_mul_div_comm, div_self hig0, mul_one]
      show f / j ∈ Rs
      rw [← e]
      exact Rs.mul_mem (hK1 f (hJ f hf)) hK4
  have hNRs := normalize_le_of_le_of_isNormal hCRs hRsnorm
  have hRle : R ≤ Rs := by
    intro x hx
    rw [hReq] at hx
    unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
    revert x
    refine fun x hx => (Algebra.adjoin_le ?_ : _ ≤ Rs) hx
    rintro y (hy | ⟨n, hn, rfl⟩)
    · exact hNRs hy
    · by_cases hn0 : (n : L) = 0
      · rw [hn0, inv_zero]; exact Rs.zero_mem
      · refine hRsinv _ (hNRs n.2) ⟨hNR _ n.2, hn0, ?_⟩
        rw [hReq]
        unfold _root_.Desingularization.LogRegularModels.localizationAt
        exact Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩)
  have hReqRs : R = Rs := le_antisymm hRle (fun x hx => hRsR x hx)
  refine ⟨Q0, ?_⟩
  rw [hReqRs]
  exact hspec

end

end Desingularization.WeakFactorization.BirationalCobordism
