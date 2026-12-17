import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialContraction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidNonzero
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialIdealExponents

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

section
variable {L : DiscreteSubfieldOver g B} {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ}

theorem mul_mem_polytopeMonoid {q q' : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid L t) (hq' : q' ∈ polytopeMonoid L t) : (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoid L t := by
  intro s
  have e : (((q.1 * q'.1 : L.E) : g.Eb)) * ((∏ i, t s i ^ (q.2 + q'.2) i : g.Ebˣ) : g.Eb) =
      ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) * ((q'.1 : g.Eb) * ((∏ i, t s i ^ q'.2 i : g.Ebˣ) : g.Eb)) := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul, Subfield.coe_mul]
    ring
  show g.vE _ ≤ 1
  rw [e, map_mul]
  exact mul_le_one' (hq s) (hq' s)

theorem mul_mem_polytopeMonoidNonzero {q q' : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoidNonzero L t) (hq' : q' ∈ polytopeMonoidNonzero L t) : (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoidNonzero L t :=
  ⟨mul_mem_polytopeMonoid hq.1 hq'.1, mul_ne_zero hq.2 hq'.2⟩

theorem one_mem_polytopeMonoidNonzero : ((1 : L.E), (0 : Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
  refine ⟨fun s => ?_, one_ne_zero⟩
  show g.vE _ ≤ 1
  simp

theorem exists_uniformizer_pow_mul_inv_mem_polytopeMonoid {q : L.E × (Fin r → ℤ)} (hq0 : q.1 ≠ 0) : ∃ n : ℕ, (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) ∈ polytopeMonoid L t := by
  have hpos : ∀ s, 0 < g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) := fun s =>
    zero_lt_iff.2 ((map_ne_zero _).2 (mul_ne_zero (fun h => hq0 (Subtype.ext h)) (Units.ne_zero _)))
  choose N hN using fun s => exists_pow_lt_of_lt_one (hpos s) L.lt
  refine ⟨Finset.univ.sup N, fun s => ?_⟩
  have e : (((L.subfieldUniformizer ^ Finset.univ.sup N * q.1⁻¹ : L.E) : g.Eb)) * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb) =
      L.ϖ ^ Finset.univ.sup N * ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb))⁻¹ := by
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val, Subfield.coe_mul, SubmonoidClass.coe_pow, Subfield.coe_inv, mul_inv]
    rw [mul_assoc]; rfl
  show g.vE _ ≤ 1
  rw [e, map_mul, map_inv₀, map_pow]
  rw [← div_eq_mul_inv]
  refine div_le_one_of_le₀ ?_ zero_le
  exact (pow_le_pow_of_le_one zero_le L.lt.le (Finset.le_sup (Finset.mem_univ s))).trans (hN s).le
end

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldFormOver g B K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}
  {A' : Subalgebra L.valuation.integer L.FormField}

theorem uniformizerForm_mem (R : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ R :=
  R.algebraMap_mem (⟨L.subfieldUniformizer, le_of_lt L.lt⟩ : L.valuation.integer)

theorem mem_monomialsAtPoint_iff {R : Subalgebra L.valuation.integer L.FormField} {x : L.FormField} :
    x ∈ monomialsAtPoint L R ↔ x ∈ R ∧ x ≠ 0 ∧ ∃ n : ℕ, L.uniformizerForm ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x} := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (h3 (Submodule.subset_span rfl : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {L.uniformizerForm})).2⟩
  · rintro ⟨h1, h2, n, hn⟩
    refine ⟨h1, h2, fun f hf => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨R.mul_mem a.2 (uniformizerForm_mem R), n, ?_⟩
    rw [smul_pow]
    exact Submodule.smul_mem _ _ hn

theorem monomialsAtPoint_mono {R S : Subalgebra L.valuation.integer L.FormField} (h : R ≤ S) {x : L.FormField} (hx : x ∈ monomialsAtPoint L R) : x ∈ monomialsAtPoint L S := by
  obtain ⟨h1, h2, n, hn⟩ := mem_monomialsAtPoint_iff.1 hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  exact mem_monomialsAtPoint_iff.2 ⟨h h1, h2, n, Submodule.mem_span_singleton.2 ⟨⟨c, h c.2⟩, hc⟩⟩

theorem monomialTerm_mem_logChartAlgebra {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid L.toDiscreteSubfieldOver t) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ logChartAlgebra L t e z :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))

theorem monomialTerm_mem_monomialsAtPoint {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ monomialsAtPoint L (logChartAlgebra L t e z) := by
  obtain ⟨n, hn⟩ := exists_uniformizer_pow_mul_inv_mem_polytopeMonoid (t := t) hq.2
  refine mem_monomialsAtPoint_iff.2 ⟨monomialTerm_mem_logChartAlgebra hq.1, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2, n, Submodule.mem_span_singleton.2 ⟨⟨_, monomialTerm_mem_logChartAlgebra (e := e) (z := z) hn⟩, ?_⟩⟩
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = L.uniformizerForm ^ n
  rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]
  have : ((L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) : L.E × (Fin r → ℤ)).1 * q.1 = L.subfieldUniformizer ^ n := by
    show L.subfieldUniformizer ^ n * q.1⁻¹ * q.1 = _
    rw [mul_assoc, inv_mul_cancel₀ hq.2, mul_one]
  rw [this]
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (L.subfieldUniformizer ^ n, -q.2 + q.2) = _
  rw [neg_add_cancel]
  simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, FunctionFieldFormOver.uniformizerForm]

theorem isMonomialAt_of_eq_span {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {R : Subalgebra L.valuation.integer L.FormField} {T : Set L.FormField} (hJ : J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T)
    (hT : T ⊆ monomialsAtPoint L R) : IsMonomialAt L J R := by
  have hTJ : T ⊆ J R := by rw [hJ]; exact Submodule.subset_span
  show J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R ∩ monomialsAtPoint L R)
  apply Set.Subset.antisymm
  · intro f hf
    rw [hJ] at hf
    exact Submodule.span_mono (fun x hx => Set.mem_inter (hTJ hx) (hT hx)) hf
  · intro f hf
    have h1 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) := Submodule.span_mono Set.inter_subset_left hf
    rw [hJ] at h1 ⊢
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at h1 ⊢
    rwa [Submodule.span_eq] at h1

def termExponents (L : FunctionFieldFormOver g B K) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (I : Set L.FormField) : Set (L.E × (Fin r → ℤ)) :=
  {q | q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ I}

theorem isMonoidIdeal_termExponents (hA' : IsLogChartWith L A' t e z) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ spec A') {I : Set L.FormField}
    (hsp : span R I = I) : EtaleInclusionFlatness.IsMonoidIdeal (polytopeMonoid L.toDiscreteSubfieldOver t) (termExponents L t e I) := by
  refine ⟨fun q hq => hq.1, fun q hq q' hq' => ⟨mul_mem_polytopeMonoidNonzero hq.1 hq', ?_⟩⟩
  have hPR : logChartAlgebra L t e z ≤ R := hA'.2.2.1.1.trans (hB.spec_iff.1 hR).2.1
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (q.1 * q'.1, q.2 + q'.2) ∈ I
  rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, ← hsp, mul_comm]
  exact Submodule.smul_mem _ (⟨_, hPR (monomialTerm_mem_logChartAlgebra hq'.1)⟩ : R) (Submodule.subset_span hq.2)

theorem eq_monomialIdeal_termExponents (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hA' : IsLogChartWith L A' t e z) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ spec A') {I : Set L.FormField}
    (hsp : span R I = I) (hmo : I = span R (I ∩ monomialsAtPoint L R)) : I = monomialIdeal L e (termExponents L t e I) R := by
  apply Set.Subset.antisymm
  · intro f hf
    rw [hmo] at hf
    refine Submodule.span_le.2 ?_ hf
    rintro y ⟨hyI, hyM⟩
    obtain ⟨q, hq, hq0, hqU⟩ := hLM kk g B K L A' r s m t e z hA' R hR y hyM
    have hT := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0
    have hy0 : y ≠ 0 := hyM.2.1
    have htI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ I := by
      rw [← hsp]
      have h2 := Submodule.smul_mem (Submodule.span R I) (⟨_, hqU.2.2⟩ : R) (Submodule.subset_span hyI)
      have h3 : (⟨_, hqU.2.2⟩ : R) • y = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by
        show (y / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)⁻¹ * y = _
        field_simp
      rwa [h3] at h2
    have h2 := Submodule.smul_mem (Submodule.span R {x | ∃ q ∈ termExponents L t e I, x = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q}) (⟨_, hqU.1⟩ : R)
      (Submodule.subset_span ⟨q, ⟨⟨hq, hq0⟩, htI⟩, rfl⟩)
    have h3 : (⟨_, hqU.1⟩ : R) • Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = y := div_mul_cancel₀ _ hT
    rwa [h3] at h2
  · intro f hf
    rw [← hsp]
    exact Submodule.span_mono (by rintro _ ⟨q, hq, rfl⟩; exact hq.2) hf

theorem inter_eq_monomialIdeal_termExponents_of_le (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hA' : IsLogChartWith L A' t e z) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) {S R : Subalgebra L.valuation.integer L.FormField}
    (hS : S ∈ spec A') (hR : R ∈ spec A') (hSR : S ≤ R) {I : Set L.FormField} (hsp : span R I = I) (hmo : I = span R (I ∩ monomialsAtPoint L R)) :
    (S : Set L.FormField) ∩ I = monomialIdeal L e (termExponents L t e I) S := by
  have hid := isMonoidIdeal_termExponents hA' hB hR hsp
  have h := logChartMonomialContraction_of_logChartFaceIdealPrime logChartFaceIdealPrime kk g B K L A' r s m t e z hA' S hS R hR hSR (termExponents L t e I) hid.1 hid.2
  rw [← eq_monomialIdeal_termExponents hLM hA' hR hsp hmo] at h
  rw [h]
  congr 1
  ext q
  constructor
  · rintro ⟨hq, u, hu, hqu⟩
    refine ⟨hq, ?_⟩
    have hT := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hu.1.2
    have h1 := hqu.2
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at h1
    rw [← hsp]
    have h2 := Submodule.smul_mem (Submodule.span R I) (⟨_, hu.2.2.2⟩ : R) (Submodule.subset_span h1)
    have h3 : (⟨_, hu.2.2.2⟩ : R) • (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by
      show (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u)⁻¹ * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u) = _
      field_simp
    rwa [h3] at h2
  · intro hq
    refine ⟨hq.1, ((1 : L.E), (0 : Fin r → ℤ)), ⟨one_mem_polytopeMonoidNonzero, ?_⟩, ?_⟩
    · rw [EtaleInclusionFlatness.monomialTerm_one]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
    · have e1 : ((q.1 * (1 : L.E), q.2 + (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) = q := Prod.ext (mul_one _) (add_zero _)
      rw [e1]; exact hq

theorem exists_isMonoidIdeal_inter_finset_eq_monomialIdeal (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hA' : IsLogChartWith L A' t e z) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ spec A')
    (Sg : Finset (Subalgebra L.valuation.integer L.FormField)) (J : Subalgebra L.valuation.integer L.FormField → Set L.FormField)
    (hSg : ∀ R ∈ Sg, R ∈ spec A' ∧ S ≤ R ∧ span R (J R) = J R ∧ J R = span R (J R ∩ monomialsAtPoint L R)) :
    ∃ 𝔠, EtaleInclusionFlatness.IsMonoidIdeal (polytopeMonoid L.toDiscreteSubfieldOver t) 𝔠 ∧ {f | f ∈ S ∧ ∀ R ∈ Sg, f ∈ J R} = monomialIdeal L e 𝔠 S := by
  classical
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := DiscreteBaseLocalization.specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have C := chartHypotheses_of_isLogChartWith L hA' hS
  induction Sg using Finset.induction_on with
  | empty =>
    refine ⟨polytopeMonoidNonzero L.toDiscreteSubfieldOver t, EtaleInclusionFlatness.isMonoidIdeal_nonzeroPairs C.mon, Set.Subset.antisymm (fun f hf => ?_) (fun f hf => ⟨EtaleInclusionFlatness.termIdealSpan_subset C.le subset_rfl hf, fun R hR => by simp at hR⟩)⟩
    have h1 : (1 : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t) S :=
      Submodule.subset_span ⟨_, one_mem_polytopeMonoidNonzero, (EtaleInclusionFlatness.monomialTerm_one e).symm⟩
    have h2 := Submodule.smul_mem _ (⟨f, hf.1⟩ : S) h1
    have h3 : (⟨f, hf.1⟩ : S) • (1 : L.FormField) = f := mul_one f
    rwa [h3] at h2
  | insert R Sg hR ih =>
    obtain ⟨𝔠, h𝔠, heq⟩ := ih fun R' hR' => hSg R' (Finset.mem_insert_of_mem hR')
    obtain ⟨hRA, hSR, hsp, hmo⟩ := hSg R (Finset.mem_insert_self _ _)
    have hc := inter_eq_monomialIdeal_termExponents_of_le hLM hA' hB hS hRA hSR hsp hmo
    have hid := isMonoidIdeal_termExponents hA' hB hRA hsp
    refine ⟨termExponents L t e (J R) ∩ 𝔠, EtaleInclusionFlatness.isMonoidIdeal_inter hid h𝔠, Set.Subset.antisymm (fun f hf => ?_) (fun f hf => ?_)⟩
    · have h1 : f ∈ (S : Set L.FormField) ∩ J R := ⟨hf.1, hf.2 R (Finset.mem_insert_self _ _)⟩
      have h2 : f ∈ {f | f ∈ S ∧ ∀ R ∈ Sg, f ∈ J R} := ⟨hf.1, fun R' hR' => hf.2 R' (Finset.mem_insert_of_mem hR')⟩
      rw [hc] at h1
      rw [heq] at h2
      exact EtaleInclusionFlatness.mem_termIdealSpan_inter C.mon C.ind hid h𝔠 C.le C.flat h1 h2
    · have h1 : f ∈ monomialIdeal L e (termExponents L t e (J R)) S := EtaleInclusionFlatness.termIdealSpan_mono Set.inter_subset_left hf
      have h2 : f ∈ monomialIdeal L e 𝔠 S := EtaleInclusionFlatness.termIdealSpan_mono Set.inter_subset_right hf
      rw [← hc] at h1
      rw [← heq] at h2
      refine ⟨h1.1, fun R' hR' => ?_⟩
      rcases Finset.mem_insert.1 hR' with rfl | hR'
      · exact h1.2
      · exact h2.2 R' hR'

theorem isMonomialAt_of_eq_monomialIdeal (hA' : IsLogChartWith L A' t e z) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ spec A')
    {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {𝔠 : Set (L.E × (Fin r → ℤ))} (h𝔠 : 𝔠 ⊆ polytopeMonoidNonzero L.toDiscreteSubfieldOver t) (hJ : J S = monomialIdeal L e 𝔠 S) : IsMonomialAt L J S := by
  have hPS : logChartAlgebra L t e z ≤ S := hA'.2.2.1.1.trans (hB.spec_iff.1 hS).2.1
  refine isMonomialAt_of_eq_span hJ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact monomialsAtPoint_mono hPS (monomialTerm_mem_monomialsAtPoint (h𝔠 hq))
end

end Desingularization.SemistableReduction.LevelIdeals.MonomialIdealExponents
