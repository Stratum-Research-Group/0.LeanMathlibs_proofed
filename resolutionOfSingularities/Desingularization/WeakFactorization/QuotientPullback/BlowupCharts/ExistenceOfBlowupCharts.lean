import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.Regularity
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientPullback.BlowupCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup

universe u

section
variable {k K L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

private theorem isUnitIn_of_dominates_of_mem {M : Type u} [Field M] [Algebra k M] {R P : Subalgebra k M}
    (hRP : _root_.Desingularization.LogRegularModels.Dominates R P) {x : M} (hx : x ∈ P)
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R x) :
    _root_.Desingularization.LogRegularModels.IsUnitIn P x := by
  by_contra hn
  have hmem : x ∈ _root_.Desingularization.LogRegularModels.nonUnits P := ⟨hx, hn⟩
  exact (hRP.2 hmem).2 hu

private theorem le_of_isLocalizationOf_of_units {M : Type u} [Field M] [Algebra k M] {A R P : Subalgebra k M}
    (hloc : IsLocalizationOf A R) (hAP : A ≤ P)
    (hu : ∀ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R b →
      _root_.Desingularization.LogRegularModels.IsUnitIn P b) : R ≤ P := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 x hx
  rw [div_eq_mul_inv]
  exact P.mul_mem (hAP ha) (hu b hb hbu).2.2

private theorem isNormal_comap_embedding (e : K →ₐ[k] L) {R : Subalgebra k L} (hR : IsNormal R) :
    IsNormal (R.comap e) := by
  intro x hx
  have h2 : IsIntegral R (e x) := by
    refine IsIntegral.map_of_comp_eq
      ((e.comp (R.comap e).val).codRestrict R (fun y => y.2)).toRingHom e.toRingHom ?_ hx
    exact RingHom.ext fun _ => rfl
  exact hR _ h2

private theorem isLocalSubalgebra_comap_embedding (e : K →ₐ[k] L) {R : Subalgebra k L} (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (R.comap e) := by
  intro x hx
  rcases hR (e x) hx with h | h
  · exact Or.inl ((isUnitIn_comap_iff e).2 h)
  · refine Or.inr ((isUnitIn_comap_iff e).2 ?_)
    simpa [map_sub, map_one] using h

private noncomputable def coordinateQuotientExtension (F : GradedExtension k K L) {g : K} (hg0 : g ≠ 0) :
    GradedExtension k K L :=
  ⟨F.embedding, F.gradingElement / F.embedding g, transcendental_coordinate_div F hg0,
    by simpa [Set.range_const] using adjoin_range_coordinate_div_eq_top F hg0, F.grading, by
      intro n x
      rw [F.mem_grading_iff]
      have he : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg0
      unfold Desingularization.SemistableReduction.BallFamilies.HasMuWeight
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨h * g ^ n, ?_⟩
        rw [map_mul, map_zpow₀, div_zpow]
        field_simp
      · rintro ⟨h, rfl⟩
        refine ⟨h / g ^ n, ?_⟩
        rw [map_div₀, map_zpow₀, div_zpow]
        field_simp⟩

theorem exists_blowup_chart_of_mem (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R : Subalgebra k L}
    (h : R ∈ blowupOfProduct F.embedding F.gradingElement Y I) (hzi : F.gradingElement⁻¹ ∉ R) {RY : Subalgebra k K} (hRY : RY ∈ Y) (ho : LiesOver F.embedding R RY)
    {g : K} (hg : g ∈ I RY) (hg0 : g ≠ 0) (hzg : F.gradingElement / F.embedding g ∈ R) (hfg : ∀ f ∈ I RY, F.embedding f / F.embedding g ∈ R) :
    ∃ Q ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I, _root_.Desingularization.LogRegularModels.Dominates Q RY ∧ R ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement F.embedding Q (F.gradingElement / F.embedding g)) ∧ LiesOver F.embedding R Q ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
  classical
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hN := ChartProperties.normalizedBlowupChartDescription k
  have hle : ∀ {M : Type u} [Field M] [Algebra k M] {A X : Subalgebra k M},
      X ∈ _root_.Desingularization.LogRegularModels.spec A → A ≤ X :=
    fun hX => ((hB.spec_iff).mp hX).2.1
  have he0 : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg0
  have h' : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup
      (productWithProjectiveLine F.embedding F.gradingElement Y)
      (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => oneIdeal)) := h
  have hBl := (hN.var (isVariety_product F hY) (gradedIdeal_isIdeal F hY hI)).1
  have hRn : IsNormal R := isNormal_of_mem_isNormalVariety hBl h'
  have hRloc : IsLocalSubalgebra R := (mem_normalizedBlowup_spec h').1
  obtain ⟨R₀, hR₀W, j, hj, hj0, hRC, hRR₀⟩ := mem_normalizedBlowup_chart_spec h'
  obtain ⟨A0, S0, hA0, hA0Y, -, -, -, hR₀A⟩ := exists_chart_at_point F hY hI hR₀W
  have hR₀z : R₀ ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement F.embedding A0 F.gradingElement) := by
    rcases hR₀A with h1 | h1
    · exact h1
    · exact absurd (hRR₀.1 (hle h1 (mem_adjoinElement_self _ _ _))) hzi
  obtain ⟨R1, hR1A, hR₀R1, huniq⟩ := exists_unique_base_of_mem_spec F.embedding hY hA0Y hR₀z
  have hR1 : R1 = RY := eq_of_over_of_over F.embedding hY hRloc (hA0Y hR1A) hRY
    (liesOver_of_dominates F.embedding hRR₀ hR₀R1) ho
  subst hR1
  obtain ⟨S1, hS1fin, hS1A, -, hS1gen⟩ := hI A0 hA0 hA0Y
  have hIRY : I R1 = _root_.Desingularization.LogRegularModels.spanIn R1 S1 := hS1gen R1 hR1A
  
  set T0 : Subalgebra k K := Algebra.adjoin k ((A0 : Set K) ∪ (fun f => f / g) '' S1) with hT0
  set D' : Subalgebra k K := _root_.Desingularization.LogRegularModels.normalization T0 with hD'def
  have hA0T0 : A0 ≤ T0 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hT0D' : T0 ≤ D' := fun x hx =>
    NormalizationFinite.mem_normalize_iff_isIntegral.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : T0)))
  have hD' : _root_.Desingularization.LogRegularModels.IsAffineChart D' := by
    have hfg0 : T0.FG := by
      obtain ⟨s, hs⟩ := hA0.1
      refine Subalgebra.fg_def.2 ⟨(s : Set K) ∪ (fun f => f / g) '' S1, s.finite_toSet.union (hS1fin.image _), ?_⟩
      apply le_antisymm
      · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
        · intro x hx
          exact hA0T0 (hs ▸ Algebra.subset_adjoin hx)
        · intro x hx
          exact Algebra.subset_adjoin (Or.inr hx)
      · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
        · intro x hx
          rw [← hs] at hx
          exact Algebra.adjoin_mono Set.subset_union_left hx
        · intro x hx
          exact Algebra.subset_adjoin (Or.inr hx)
    have hsp : SpansFractionField T0 := by
      intro x
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0.2.1 x
      exact ⟨a, hA0T0 ha, b, hA0T0 hb, hb0, rfl⟩
    exact ((normalizationFinite k) hfg0 hsp).1
  have hE' : _root_.Desingularization.LogRegularModels.IsAffineChart
      (adjoinElement F.embedding D' (F.gradingElement / F.embedding g)) :=
    isChart_adjoinElement (coordinateQuotientExtension F hg0) hD'
  set t := F.gradingElement / F.embedding g with ht
  set E' := adjoinElement F.embedding D' t with hE'def
  set S := R.comap F.embedding with hSdef
  have hSn : IsNormal S := isNormal_comap_embedding F.embedding hRn
  have hSloc : IsLocalSubalgebra S := isLocalSubalgebra_comap_embedding F.embedding hRloc
  have hR1S : R1 ≤ S := fun x hx => ho.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
  have hA0R1 : A0 ≤ R1 := hle hR1A
  have hS1I : ∀ s ∈ S1, s ∈ I R1 := fun s hs => by
    rw [hIRY]
    exact Submodule.subset_span hs
  have hT0S : T0 ≤ S := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hR1S (hA0R1 hx)) ?_)
    rintro _ ⟨s, hs, rfl⟩
    show F.embedding (s / g) ∈ R
    rw [map_div₀]
    exact hfg s (hS1I s hs)
  have hD'S : D' ≤ S := normalize_le_of_le_of_isNormal hT0S hSn
  have hE'R : E' ≤ R := adjoinElement_le F.embedding (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact hD'S hx) hzg
  obtain ⟨P, ⟨hPE, hRP⟩, -⟩ := hB.centre hRloc hE'R
  have hPpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint P := ⟨E', hE', hPE⟩
  have hPn : IsNormal P := (hB.pt hPpt).2.1
  have hE'P : E' ≤ P := hle hPE
  have hD'P : ∀ x ∈ D', F.embedding x ∈ P := fun x hx =>
    hE'P (map_le_adjoinElement F.embedding D' t (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
  have htP : t ∈ P := hE'P (mem_adjoinElement_self _ _ _)
  have hunitP : ∀ x ∈ P, _root_.Desingularization.LogRegularModels.IsUnitIn R x →
      _root_.Desingularization.LogRegularModels.IsUnitIn P x := fun x hx hu => isUnitIn_of_dominates_of_mem hRP hx hu
  have hA0P : ∀ x ∈ A0, F.embedding x ∈ P := fun x hx => hD'P x (hT0D' (hA0T0 hx))
  have hR1P : ∀ x ∈ R1, F.embedding x ∈ P := by
    have hle' := le_of_isLocalizationOf_of_units (P := P.comap F.embedding) ((hB.spec_iff.mp hR1A).2) (fun x hx => hA0P x hx)
      (fun b hb hbu => (isUnitIn_comap_iff F.embedding).2 (hunitP _ (hA0P b hb)
        ((isUnitIn_comap_iff F.embedding).1 ⟨hR1S hbu.1, hbu.2.1, hR1S hbu.2.2⟩)))
    exact fun x hx => hle' hx
  have hgR1 : g ∈ R1 := ideal_subset_of_isCoherentIdeal I hY hI hRY hg
  have hzP : F.gradingElement ∈ P := by
    have hz : F.gradingElement = t * F.embedding g := by
      rw [ht]
      field_simp
    rw [hz]
    exact P.mul_mem htP (hR1P g hgR1)
  have hA0zP : adjoinElement F.embedding A0 F.gradingElement ≤ P :=
    adjoinElement_le F.embedding (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hA0P x hx) hzP
  have hR₀P : R₀ ≤ P := le_of_isLocalizationOf_of_units ((hB.spec_iff.mp hR₀z).2) hA0zP (fun b hb hbu =>
    hunitP b (hA0zP hb) ⟨hRR₀.1 hbu.1, hbu.2.1, hRR₀.1 hbu.2.2⟩)
  have hzR₀ : F.gradingElement ∈ R₀ := hle hR₀z (mem_adjoinElement_self _ _ _)
  have hK0 : ∀ x ∈ I R1, F.embedding x / F.embedding g ∈ P := by
    intro x hx
    rw [hIRY] at hx
    have hx' : x ∈ Submodule.span R1 S1 := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      rw [← map_div₀]
      exact hD'P _ (hT0D' (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [map_add, add_div]
      exact P.add_mem ihx ihy
    | smul r x _ ihx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_div_assoc]
      exact P.mul_mem (hR1P _ r.2) ihx
  have hK1 : ∀ x ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => oneIdeal) R₀,
      x / F.embedding g ∈ P := by
    intro x hx
    rcases mem_gradedIdeal_iff.1 hx with ⟨-, hxs⟩ | ⟨hz, -⟩
    swap
    · exact absurd hzR₀ hz
    have hx' : x ∈ Submodule.span R₀ (homogeneousGenerators F.embedding F.gradingElement Y
        (cobordismIdeals I) Set.univ 1 R₀) := hxs
    clear hx hxs
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, -, R', hR'Y, hR₀R', h0, hh0, rfl⟩ := hy
      have hR' : R' = R1 := huniq R' hR'Y hR₀R'
      subst hR'
      cases a with
      | zero =>
        rw [cobordismIdeals_zero] at hh0
        simpa using hK0 h0 hh0
      | succ n =>
        rw [cobordismIdeals_succ] at hh0
        have hh0' : h0 ∈ R' := hh0
        have heq : F.embedding h0 * F.gradingElement ^ ((1 : ℤ) * ((n + 1 : ℕ) : ℤ)) / F.embedding g
            = F.embedding h0 * F.gradingElement ^ n * t := by
          rw [ht, one_mul, zpow_natCast, pow_succ]
          field_simp
        rw [heq]
        exact P.mul_mem (P.mul_mem (hR1P h0 hh0') (P.pow_mem hzP n)) htP
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [add_div]
      exact P.add_mem ihx ihy
    | smul r x _ ihx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact P.mul_mem (hR₀P r.2) ihx
  have hegJ : F.embedding g ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => oneIdeal) R₀ := by
    refine mem_gradedIdeal_iff.2 (Or.inl ⟨hzR₀, Submodule.subset_span ⟨0, Set.mem_univ _, R1, hRY, hR₀R1, g, ?_, ?_⟩⟩)
    · rw [cobordismIdeals_zero]
      exact hg
    · simp
  have hCR := hle hRC
  have hadjC : ∀ x ∈ Algebra.adjoin k ((R₀ : Set L) ∪ (fun f => f / j) ''
      gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => oneIdeal) R₀),
      x ∈ _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R₀ : Set L) ∪ (fun f => f / j) ''
        gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => oneIdeal) R₀)) :=
    fun x hx => NormalizationFinite.mem_normalize_iff_isIntegral.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin _ _)))
  have hjg : j / F.embedding g ∈ P := hK1 j hj
  have hgj : F.embedding g / j ∈ R := hCR (hadjC _ (Algebra.subset_adjoin (Or.inr ⟨_, hegJ, rfl⟩)))
  have hjgU : _root_.Desingularization.LogRegularModels.IsUnitIn P (j / F.embedding g) :=
    hunitP _ hjg ⟨hRP.1 hjg, div_ne_zero hj0 he0, by rw [inv_div]; exact hgj⟩
  have hJP : ∀ x ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => oneIdeal) R₀,
      x / j ∈ P := fun x hx => by
    have hxj : x / j = x / F.embedding g * (j / F.embedding g)⁻¹ := by
      field_simp
    rw [hxj]
    exact P.mul_mem (hK1 x hx) hjgU.2.2
  have hadjP : Algebra.adjoin k ((R₀ : Set L) ∪ (fun f => f / j) ''
      gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => oneIdeal) R₀) ≤ P := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hR₀P hx) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hJP x hx
  have hCP := normalize_le_of_le_of_isNormal hadjP hPn
  have hRleP : R ≤ P := le_of_isLocalizationOf_of_units ((hB.spec_iff.mp hRC).2) hCP (fun b hb hbu => hunitP b (hCP hb) hbu)
  have hPR : P = R := le_antisymm hRP.1 hRleP
  rw [hPR] at hPE
  set TY : Subalgebra k K := Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / g) '' I R1) with hTYdef
  set DY : Subalgebra k K := _root_.Desingularization.LogRegularModels.normalization TY with hDYdef
  have hTYS : TY ≤ S := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hR1S hx) ?_)
    rintro _ ⟨f, hf, rfl⟩
    show F.embedding (f / g) ∈ R
    rw [map_div₀]
    exact hfg f hf
  have hDYS : DY ≤ S := normalize_le_of_le_of_isNormal hTYS hSn
  obtain ⟨Q, ⟨hQD, hSQ⟩, -⟩ := hB.centre hSloc hDYS
  have hDYQ : DY ≤ Q := hle hQD
  have hTYQ : TY ≤ Q := fun x hx =>
    hDYQ (NormalizationFinite.mem_normalize_iff_isIntegral.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : TY))))
  have hR1Q : R1 ≤ Q := fun x hx => hTYQ (Algebra.subset_adjoin (Or.inl hx))
  have hSR1 : _root_.Desingularization.LogRegularModels.Dominates S R1 :=
    (over_iff_dominates_comap F.embedding).1 ho
  have hQdom : _root_.Desingularization.LogRegularModels.Dominates Q R1 := by
    refine ⟨hR1Q, fun x hx => ⟨hR1Q hx.1, fun hu => ?_⟩⟩
    exact (hSR1.2 hx).2 ⟨hSQ.1 hu.1, hu.2.1, hSQ.1 hu.2.2⟩
  have hQbl : Q ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I :=
    ⟨R1, hRY, g, hg, hg0, DY, rfl, hQD, hQdom⟩
  have hQn : IsNormal Q := isNormal_of_mem_isNormalVariety (hN.var hY hI).1 hQbl
  have hT0Q : T0 ≤ Q := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hR1Q (hA0R1 hx)) ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact hTYQ (Algebra.subset_adjoin (Or.inr ⟨s, hS1I s hs, rfl⟩))
  have hD'Q : D' ≤ Q := normalize_le_of_le_of_isNormal hT0Q hQn
  have hE'Qt : E' ≤ adjoinElement F.embedding Q t := adjoinElement_mono F.embedding hD'Q t
  have hQtR : adjoinElement F.embedding Q t ≤ R := adjoinElement_le F.embedding (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact hSQ.1 hx) hzg
  exact ⟨Q, hQbl, hQdom, hB.mid hPE hE'Qt hQtR, (over_iff_dominates_comap F.embedding).2 hSQ, ⟨E', hE', hPE⟩⟩

end
end Desingularization.WeakFactorization.QuotientPullback.BlowupCharts
