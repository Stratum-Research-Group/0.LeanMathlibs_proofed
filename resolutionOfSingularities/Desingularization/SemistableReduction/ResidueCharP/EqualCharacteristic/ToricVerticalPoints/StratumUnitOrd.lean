import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.LogChartTermDivision
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.GeneratedFace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
universe u
section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.GeneratedFaces

theorem exists_stratum_isUnitIn_iff_ord_eq_zero (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk)
    (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsNonUnit : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hCF : LogCharts.FaceEqUnitFaceOfGeneralization vk) (hFP : FaceRadicalPrime vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, (∃ ξ ∈ componentsThrough V (pullback X π₀) R, ord (pullback X π₀) ξ m = 0) → ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ componentsThrough V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0) := by
  intro K _ _ X π₀ V hGS R hR m hm ⟨ξ₀, hξ₀c, hξ₀0⟩
  obtain ⟨hX, hπ₀, hVv, hOv, hgood, c0, hc0, hclt, hradc⟩ := hGS
  have hcompV : ∀ ξ ∈ V, IsBoundaryComponent (pullback X π₀) ξ → IsVertical ξ := fun ξ hξV hξC => by
    obtain ⟨g, hg, hgU, -⟩ := hξC.2
    exact Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.VerticalUnits.isVertical_of_not_isUnitIn_monomial hc0 hclt (hradc ξ hξV) hg hgU
  have vt_down : ∀ ζ ζ' : Subalgebra vk.integer K, ζ ≤ ζ' → IsVertical ζ' → IsVertical ζ := by
    rintro ζ ζ' hle ⟨a, ha0, halt, haN⟩
    exact ⟨a, ha0, halt, algebraMap_mem_of_valuation_le_one ζ halt.le, fun hU => haN.2 (isUnitIn_mono hle hU)⟩
  have hvR : IsVertical R := vt_down R ξ₀ hξ₀c.2.1 (hcompV ξ₀ hξ₀c.1 hξ₀c.2.2)
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdealSheaf V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR hvR
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨hAc, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : away A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.monoid, monomialTerm C.e b ∈ R := monomialTerm_mem_of_isPoint hTermMemMonomialsNonUnit hPtR hπR C
  obtain ⟨a, haQ, ha1, hma⟩ := hMonomialEqUnitMulTerm K (pullback X π₀) R hPtR C m hm
  have hea0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e ha1
  let F : Set (k × (Fin C.r → ℤ)) := faceGeneratedBy C.monoid a
  have hFle : F ⊆ C.monoid := faceGeneratedBy_subset _ _
  have hF1 : ((1 : k), (0 : Fin C.r → ℤ)) ∈ F := one_zero_mem_faceGeneratedBy C.t a
  have hFmul : ∀ b ∈ F, ∀ b' ∈ F, (b.1 * b'.1, b.2 + b'.2) ∈ F := mul_mem_faceGeneratedBy C.t a
  have hFface : ∀ b ∈ C.monoid, ∀ b' ∈ C.monoid, (b.1 * b'.1, b.2 + b'.2) ∈ F → b ∈ F := mem_faceGeneratedBy_of_mul_mem C.t a
  have haF : a ∈ F := mem_faceGeneratedBy_self C.t haQ
  obtain ⟨η, hηR, hηchar⟩ := hFP K (pullback X π₀) R hPtR C F hFle hF1 hFmul hFface
  have hηV : η ∈ V ∧ R ≤ η := (hV.gen hVv hR).mp hηR
  have hR0 : ∀ b ∈ C.monoid, b.1 ≠ 0 → IsUnitIn R (monomialTerm C.e b) → b ∈ F := by
    intro b hb hb1 hbU
    refine mem_faceGeneratedBy_of_inv_mem C.t a hb hb1 ?_
    by_contra hn
    exact (((hTermMemMonomialsNonUnit K (pullback X π₀) R hPtR hπR C b hb hb1).2).mpr hn).2 hbU
  obtain ⟨R', hR'A', hRR', hR'F⟩ :=
    hCF K (pullback X π₀) (away A s) C.r C.c C.d C.e C.monoid F C.y C.W a₀ hL hFle hF1 hFmul hFface R hRA' hR0
  have hR'R : R' ∈ spec R := hB.mid hR'A' hA'R hRR'
  have hR'η : R' ≤ η := (hηchar R' hR'R).mp (fun b hb hb1 hbF hU => hbF ((hR'F b hb hb1).mp hU))
  have hηF : ∀ b ∈ C.monoid, b.1 ≠ 0 → (IsUnitIn η (monomialTerm C.e b) ↔ b ∈ F) := by
    intro b hb hb1; constructor
    · intro hU; by_contra hbF
      exact ((hηchar η hηR).mpr le_rfl) b hb hb1 hbF hU
    · intro hbF; exact isUnitIn_mono hR'η ((hR'F b hb hb1).mpr hbF)
  have hmη : IsUnitIn η m := isUnitIn_of_div hea0 (isUnitIn_mono hηV.2 hma) ((hηF a haQ ha1).mpr haF)
  let E : Set K := {x | ∃ b ∈ C.monoid, b.1 ≠ 0 ∧ b ∉ F ∧ x = monomialTerm C.e b}
  have hEη : E ⊆ η := by rintro x ⟨b, hb, -, -, rfl⟩; exact hηV.2 (hQR b hb)
  have hEsub : E ⊆ nonunitsIn η ∩ monomials (pullback X π₀) η := by
    rintro x ⟨b, hb, hb1, hbF, rfl⟩
    refine ⟨⟨hηV.2 (hQR b hb), fun hU => hbF ((hηF b hb hb1).mp hU)⟩, ?_⟩
    exact mem_monomials_pullback_of_le_of_isOver hB hV hI hX hπ₀ hVv hOv hR hηV.1 hηV.2 (hTermMemMonomialsNonUnit K (pullback X π₀) R hPtR hπR C b hb hb1).1
  have hrad : nonunitsIn η ⊆ radical η E := by
    intro x hx
    by_contra hxr
    have hxJ : (⟨x, hx.1⟩ : η) ∉ (Ideal.span {z : η | (z : K) ∈ E}).radical :=
      fun h => hxr ((mem_radical_iff_mem_radical_ideal_span hEη _).mpr h)
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hxJ
    push Not at hxJ
    obtain ⟨P, ⟨hJP, hP⟩, hxP⟩ := hxJ
    have hη' : localizationAt η P ∈ spec η := ⟨P, hP, rfl⟩
    have hη'R : localizationAt η P ∈ spec R := hB.trans hηR hη'
    have hle : localizationAt η P ≤ η := (hηchar _ hη'R).mp (by
      intro b hb hb1 hbF hU
      have hz : (⟨monomialTerm C.e b, hEη ⟨b, hb, hb1, hbF, rfl⟩⟩ : η) ∈ P :=
        hJP (Ideal.subset_span ⟨b, hb, hb1, hbF, rfl⟩)
      exact (UniformizerPowers.isUnitIn_localizationAt_iff hP ⟨monomialTerm C.e b, hEη ⟨b, hb, hb1, hbF, rfl⟩⟩).mp hU hz)
    have hxU : IsUnitIn (localizationAt η P) x := (UniformizerPowers.isUnitIn_localizationAt_iff hP ⟨x, hx.1⟩).mpr hxP
    exact hx.2 (isUnitIn_mono hle hxU)
  have hiff : ∀ ξ ∈ componentsThrough V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0) := by
    rintro ξ ⟨hξV, hRξ, hξC⟩
    have hmξ : m ∈ monomials (pullback X π₀) ξ := mem_monomials_pullback_of_le_of_isOver hB hV hI hX hπ₀ hVv hOv hR hξV hRξ hm
    constructor
    · intro hηξ; exact ord_eq_zero_of_isUnitIn (isUnitIn_mono hηξ hmη)
    · intro h0
      have hmU : IsUnitIn ξ m := isUnitIn_of_ord_eq_zero hξC hmξ h0
      have heaξ : IsUnitIn ξ (monomialTerm C.e a) := by
        have h1 := isUnitIn_div hmU (isUnitIn_mono hRξ hma)
        have e1 : m / (m / monomialTerm C.e a) = monomialTerm C.e a := by field_simp [hmU.2.1]
        rwa [e1] at h1
      let Gf : Set (k × (Fin C.r → ℤ)) := {b | b ∈ C.monoid ∧ b.1 ≠ 0 ∧ IsUnitIn ξ (monomialTerm C.e b)}
      have hG1 : ((1 : k), (0 : Fin C.r → ℤ)) ∈ Gf :=
        ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, one_ne_zero, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const, map_one]; exact isUnitIn_one ξ⟩
      have hGmul : ∀ b ∈ Gf, ∀ b' ∈ Gf, (b.1 * b'.1, b.2 + b'.2) ∈ Gf := by
        rintro b1 ⟨h1, n1, u1⟩ b2 ⟨h2, n2, u2⟩
        exact ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid h1 h2, mul_ne_zero n1 n2, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]; exact isUnitIn_mul u1 u2⟩
      have hGface : ∀ b ∈ C.monoid, ∀ b' ∈ C.monoid, (b.1 * b'.1, b.2 + b'.2) ∈ Gf → b ∈ Gf := by
        rintro b hb b' hb' ⟨-, hn, hU⟩
        rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at hU
        exact ⟨hb, left_ne_zero_of_mul hn, isUnitIn_of_mul_left (hRξ (hQR b hb)) (hRξ (hQR b' hb')) hU⟩
      have hFG : ∀ b ∈ F, b ∈ Gf := fun b hb =>
        ⟨hb.1, ne_zero_of_mem_faceGeneratedBy ha1 hb, isUnitIn_monomialTerm_of_mem_faceGeneratedBy (fun b hb => hRξ (hQR b hb)) heaξ hb⟩
      obtain ⟨ηG, hηGR, hGchar⟩ := hFP K (pullback X π₀) R hPtR C Gf (fun b hb => hb.1) hG1 hGmul hGface
      have hξR : ξ ∈ spec R := (hV.gen hVv hR).mpr ⟨hξV, hRξ⟩
      have hξηG : ξ ≤ ηG := (hGchar ξ hξR).mp (fun b hb hb1 hbG hU => hbG ⟨hb, hb1, hU⟩)
      have hηηG : η ≤ ηG := (hGchar η hηR).mp (fun b hb hb1 hbG hU => hbG (hFG b ((hηF b hb hb1).mp hU)))
      have hGnU : ∀ b ∈ C.monoid, b.1 ≠ 0 → b ∉ Gf → ¬ IsUnitIn ηG (monomialTerm C.e b) := (hGchar ηG hηGR).mpr le_rfl
      have hξA' : ξ ∈ spec (away A s) := hV.chart_mem hVv hA'V hξV (le_trans hA'R hRξ)
      have hmono : ∀ y ∈ nonunitsIn ξ ∩ monomials (pullback X π₀) ξ, y ∈ nonunitsIn ηG := by
        rintro y ⟨hyN, hyM⟩
        obtain ⟨b, hb, hb1, hu⟩ := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.VerticalUnits.exists_term_isUnitIn_div_of_isLogChart hCG hMonomialEqUnitMulTerm hL hξA' (hcompV ξ hξV hξC) hyM
        have hb0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e hb1
        have hbG : b ∉ Gf := fun h => hyN.2 (isUnitIn_of_div hb0 hu h.2.2)
        refine ⟨hξηG hyN.1, fun hyU => hGnU b hb hb1 hbG ?_⟩
        have h1 := isUnitIn_div hyU (isUnitIn_mono hξηG hu)
        have e1 : y / (y / monomialTerm C.e b) = monomialTerm C.e b := by field_simp [hyU.2.1]
        rwa [e1] at h1
      have hηGξ : ηG ≤ ξ := by
        have hηGs : ηG ∈ spec ξ := hB.mid hηGR hRξ hξηG
        obtain ⟨hLηG, -, hloc⟩ := hB.spec_iff.mp hηGs
        intro z hz
        obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc z hz
        have hb'ξ : IsUnitIn ξ b' := by
          by_contra hn
          obtain ⟨-, n, hn'⟩ := hξC.1.2 ⟨hb', hn⟩
          have h2 : span ξ (nonunitsIn ξ ∩ monomials (pullback X π₀) ξ) ⊆ nonunitsIn ηG := by
            intro w hw
            rw [← hB.nonU_add hLηG]
            exact span_subset_span_of_le hξηG _ (span_mono hmono hw)
          exact (h2 hn').2 (isUnitIn_pow hb'U n)
        rw [div_eq_mul_inv]; exact ξ.mul_mem ha' hb'ξ.2.2
      exact le_trans hηηG hηGξ
  have hvη : IsVertical η := vt_down η ξ₀ ((hiff ξ₀ hξ₀c).mpr hξ₀0) (hcompV ξ₀ hξ₀c.1 hξ₀c.2.2)
  have hst : IsStratum (pullback X π₀) η := ⟨hgood η hηV.1 hvη, fun x hx => radical_subset_radical_of_subset hEsub (hrad hx)⟩
  exact ⟨η, hηV.1, hηV.2, hst, hmη, hiff⟩
end
end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
