import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.ChartCoverResidues
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

attribute [local instance] chartAlgebra tubeRingAlgebra

namespace ChartCover

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  {TA : S.TubeChart i j h₁ h₂} {B : Type u} [CommRing B] [Algebra k B] (d : ChartData S TA B)

variable {L : Type u} [Field L] [Algebra k L] (ι : B →ₐ[k] L) (hι : Function.Injective ι)
  (Fr : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* L) (Ψ : S.AmbientFunctionField →ₐ[k] L)

def IsPatch (D : S.PatchAtlas) (a : Fin D.numPatches) : Prop :=
  ∃ (h : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) (n : ℕ) (jj nf : Ideal (S.normalizedChart h 𝔞 b)),
    D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf

def GoodElement (D : S.PatchAtlas) (w : B) : Prop :=
  ∃ (a : Fin D.numPatches) (e₁ e₂ e₃ : ℕ), w ≠ 0 ∧ IsPatch D a ∧
    ι w = ι (d.hom (unitElement S i j)) ^ e₁ * Ψ (D.firstDenominator a) ^ e₂ * Ψ (D.secondDenominator a) ^ e₃ ∧
    (ι (d.hom (unitElement S i j)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι w) ∧ (Ψ (D.firstDenominator a))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι w) ∧
    (Ψ (D.secondDenominator a))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι w)

variable {d ι Fr Ψ} in
include hι in
theorem exists_good_element [IsDomain B] (hFr : FractionCompatibility d ι Fr) (hΨ : CoordinateCompatibility d ι Fr Ψ) (D : S.PatchAtlas) (hL : S.SmoothChartsExist)
    (hC : D.IsCovering) (𝔪 : Ideal B) [h𝔪 : 𝔪.IsMaximal] (hT : d.hom TA.embeddingData.parameter ∈ 𝔪) :
    ∃ w, GoodElement d ι Ψ D w ∧ w ∉ 𝔪 := by
  classical
  let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  obtain ⟨hc₁, -, -⟩ := S.consts
  have hinner : S.innerBound ≠ 0 := by omega
  have hM : S.M ≠ 0 := by have := S.innerBound_le; omega
  have hu𝔪 : d.hom (unitElement S i j) ∉ 𝔪 := unitElement_not_mem_of_parameter_mem d 𝔪 hT
  have hune : d.hom (unitElement S i j) ≠ 0 := fun h0 => hu𝔪 (h0 ▸ 𝔪.zero_mem)
  have hprime : 𝔪.IsPrime := inferInstance
  
  have hsub : ∀ ξ : S.ParameterRing →ₐ[k] B ⧸ 𝔪, S.tValue ξ = 0 → ∀ p : MvPolynomial (Fin S.L) k,
      ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl p)) =
        MvPolynomial.aeval (S.coefficientMapValues ξ) p := by
    intro ξ hξ p
    have hξ' : ξ (MvPolynomial.X none) = 0 := hξ
    rw [parameterSubstitution.eq_1, MvPolynomial.aeval_rename, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun f => MvPolynomial.aeval f p) (funext fun l => ?_)
    change ξ (S.ofFraction (S.coefficientMap (MvPolynomial.X l)) +
        MvPolynomial.X none ^ S.M * MvPolynomial.X (some (Sum.inl l))) =
      ξ (S.ofFraction (S.coefficientMap (MvPolynomial.X l)))
    rw [map_add, map_mul, map_pow, hξ', zero_pow hM, zero_mul, add_zero]
  
  have hf₀ : IsUnit (algebraMap B (Localization.Away (d.hom (unitElement S i j))) (d.hom (unitElement S i j))) :=
    IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨hI, hAtop⟩ := residue_mem_base_ideal d 𝔪 hu𝔪 hf₀
  have ht₀ : S.tValue ((awayToResidue (k := k) 𝔪 hu𝔪).comp (coordinateMap d hf₀)) = 0 := by
    rw [residue_parameter]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hT
  obtain ⟨-, Hs, 𝔞f, 𝔟f, hA, hHs⟩ := hC
  
  obtain ⟨h, hmem, hhc⟩ : ∃ h ∈ Hs, MvPolynomial.aeval
      (S.coefficientMapValues ((awayToResidue (k := k) 𝔪 hu𝔪).comp (coordinateMap d hf₀))) h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    set e := (MvPolynomial.aeval (R := k)
      (S.coefficientMapValues ((awayToResidue (k := k) 𝔪 hu𝔪).comp (coordinateMap d hf₀)))).toRingHom with he
    have hker : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
    have hle : Ideal.span (↑Hs) ⊔ S.quotientIdealI ≤ RingHom.ker e := by
      refine sup_le (Ideal.span_le.2 fun x hx => RingHom.mem_ker.2 (hcon x hx)) fun x hx => RingHom.mem_ker.2 (hI x hx)
    have hAle : S.quotientIdealA ≤ RingHom.ker e :=
      hA.trans ((Ideal.radical_mono hle).trans hker.radical.le)
    have hbot : Ideal.map e S.quotientIdealA = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker]
      exact hAle
    rw [hbot] at hAtop
    exact bot_ne_top hAtop
  obtain ⟨hhA, hframe, hh, h𝔟⟩ := hHs h hmem
  
  have hbase : S.baseEmbedding h = S.polynomialEmbed (MvPolynomial.rename Sum.inl h) := by
    have hr : MvPolynomial.rename (Sum.elim Sum.inl fun _ => Sum.inr (Sum.inl ()) :
          Fin S.L ⊕ Unit → Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank)
        (MvPolynomial.rename (Sum.inl : Fin S.L → Fin S.L ⊕ Unit) h) =
        (MvPolynomial.rename (Sum.inl : Fin S.L → Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) h : MvPolynomial _ k) := by
      rw [MvPolynomial.rename_rename]
      rfl
    exact congrArg (IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k)
      S.AmbientFunctionField) hr.symm
  obtain ⟨⟨g, d₁⟩, hgd⟩ := IsLocalization.surj (Submonoid.powers (d.hom (unitElement S i j)))
    (coordinateMap d hf₀ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
  change _ * algebraMap B _ (d₁ : B) = algebraMap B _ g at hgd
  obtain ⟨n₁, hn₁⟩ := d₁.2
  have hH : Ψ (S.baseEmbedding h) * ι (d.hom (unitElement S i j)) ^ n₁ = ι g := by
    have h' := congrArg (awayToField ι hι hune) hgd
    rw [map_mul, awayToField_algebraMap, awayToField_algebraMap,
      ← coordinateMap_polynomial hι hFr hΨ hune hf₀, ← hbase, ← hn₁, map_pow] at h'
    exact h'
  have hg𝔪 : g ∉ 𝔪 := by
    intro hgm
    have h' := congrArg (awayToResidue (k := k) 𝔪 hu𝔪) hgd
    rw [map_mul, awayToResidue_algebraMap, awayToResidue_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.2 hgm, ← hn₁, map_pow] at h'
    have hP : awayToResidue (k := k) 𝔪 hu𝔪
        (coordinateMap d hf₀ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) ≠ 0 := by
      rw [← AlgHom.comp_apply, hsub _ ht₀ h]
      exact hhc
    exact mul_ne_zero hP (pow_ne_zero _ (mk_ne_zero_of_not_mem 𝔪 hu𝔪)) h'
  
  obtain ⟨s, hs_def⟩ : ∃ s, s = d.hom (unitElement S i j) * g := ⟨_, rfl⟩
  have hs : s ∉ 𝔪 := by
    rw [hs_def]
    intro hm
    rcases hprime.mem_or_mem hm with h' | h'
    exacts [hu𝔪 h', hg𝔪 h']
  have hsne : s ≠ 0 := fun h0 => hs (h0 ▸ 𝔪.zero_mem)
  have hsu : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)) *
      algebraMap B (Localization.Away s) g) := by
    rw [← map_mul, ← hs_def]
    exact IsLocalization.Away.algebraMap_isUnit s
  have hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j))) :=
    isUnit_of_mul_isUnit_left hsu
  have hgu : IsUnit (algebraMap B (Localization.Away s) g) := isUnit_of_mul_isUnit_right hsu
  have hPs : coordinateMap d hf (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) *
      algebraMap B (Localization.Away s) (d.hom (unitElement S i j) ^ n₁) = algebraMap B _ g := by
    apply awayToField_injective ι hι hsne
    rw [map_mul, awayToField_algebraMap, awayToField_algebraMap,
      ← coordinateMap_polynomial hι hFr hΨ hsne hf, ← hbase, map_pow, hH]
  have hv : IsUnit ((coordinateMap d hf).toRingHom (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
    have h' : IsUnit (coordinateMap d hf (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) *
        algebraMap B (Localization.Away s) (d.hom (unitElement S i j) ^ n₁)) := by
      rw [hPs]
      exact hgu
    exact isUnit_of_mul_isUnit_left h'
  have hres : awayToResidue (k := k) 𝔪 hs (coordinateMap d hf (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) *
      Ideal.Quotient.mk 𝔪 (d.hom (unitElement S i j)) ^ n₁ = Ideal.Quotient.mk 𝔪 g := by
    have h' := congrArg (awayToResidue (k := k) 𝔪 hs) hPs
    rw [map_mul, awayToResidue_algebraMap, awayToResidue_algebraMap, map_pow] at h'
    exact h'
  have hu' : IsUnit (((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf))
      (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
    refine Ne.isUnit ?_
    rw [AlgHom.comp_apply]
    intro h0
    rw [h0, zero_mul] at hres
    exact mk_ne_zero_of_not_mem 𝔪 hg𝔪 hres.symm
  
  obtain ⟨hLA, -⟩ := hL
  obtain ⟨φ, hφ1, hφ2, -, -⟩ := hLA h hhA
  have hφc : S.IsCoordinateCompatible h φ := ⟨hφ1, hφ2⟩
  have htv : S.tValue ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) = 0 := by
    rw [residue_parameter]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hT
  have hfib := residue_in_formal_fibre d 𝔪 hs hf hT
  have hloc := hframe φ hφc (B ⧸ 𝔪) ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) hu'
    (by rw [htv]; exact zero_pow hinner)
  have hmap := (hloc.1 hfib).2
  obtain ⟨ψκ, hψκ⟩ : ∃ ψ : S.DilatationPolynomialRing h →+* B ⧸ 𝔪,
      ψ = (IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu').comp φ := ⟨_, rfl⟩
  rw [← hψκ] at hmap
  obtain ⟨b₀, hb₀, hb₀ne⟩ : ∃ b₀ ∈ 𝔟f h, ψκ b₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : Ideal.map ψκ (𝔟f h) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker]
      intro x hx
      exact RingHom.mem_ker.2 (hcon x hx)
    rw [hbot] at hmap
    exact bot_ne_top hmap
  have key : ∀ T : Set (S.DilatationPolynomialRing h), b₀ ∈ (Ideal.span T).radical → ∃ b ∈ T, ψκ b ≠ 0 := by
    intro T hrad
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr⟩ := Ideal.mem_radical_iff.1 hrad
    have hle : Ideal.span T ≤ RingHom.ker ψκ := Ideal.span_le.2 fun x hx => RingHom.mem_ker.2 (hcon x hx)
    have h0 := RingHom.mem_ker.1 (hle hr)
    rw [map_pow] at h0
    exact hb₀ne (IsNilpotent.eq_zero ⟨r, h0⟩)
  obtain ⟨b, ⟨a, φb, hb, n, jj, nf, hstd⟩, hbne⟩ := key _ (h𝔟 hb₀)
  obtain ⟨-, -, -, -, -, -, hfd, hsd, -⟩ := id hstd
  
  obtain ⟨Qb, hQb⟩ : ∃ Qb : Localization.Away s,
      Qb = IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hv (φ b) := ⟨_, rfl⟩
  have hcompat : awayToField ι hι hsne Qb = Ψ (toField hh b) := by
    rw [hQb]
    exact coordinateMap_compatible hι hFr hΨ hsne hf hh hφc hv b
  have hext : ∀ z : Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)),
      IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu' z =
        awayToResidue (k := k) 𝔪 hs
          (IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hv z) := by
    intro z
    have hj := IsLocalization.ringHom_ext (M := Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
      (S := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
      (j := IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu')
      (k := (awayToResidue (k := k) 𝔪 hs).toRingHom.comp
        (IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hv)) (RingHom.ext fun x => by
        simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
        rfl)
    exact RingHom.congr_fun hj z
  have hlink : ψκ b = awayToResidue (k := k) 𝔪 hs Qb := by
    rw [hQb, hψκ, RingHom.comp_apply]
    exact hext (φ b)
  have hQne : awayToResidue (k := k) 𝔪 hs Qb ≠ 0 := hlink ▸ hbne
  obtain ⟨⟨β, d₂⟩, hβ⟩ := IsLocalization.surj (Submonoid.powers s) Qb
  change Qb * algebraMap B _ (d₂ : B) = algebraMap B _ β at hβ
  obtain ⟨n₂, hn₂⟩ := d₂.2
  have hιs : ι s = ι (d.hom (unitElement S i j)) * ι g := by rw [hs_def, map_mul]
  have hB : Ψ (toField hh b) * (ι (d.hom (unitElement S i j)) * ι g) ^ n₂ = ι β := by
    have h' := congrArg (awayToField ι hι hsne) hβ
    rw [map_mul, hcompat, awayToField_algebraMap, awayToField_algebraMap, ← hn₂, map_pow] at h'
    calc Ψ (toField hh b) * (ι (d.hom (unitElement S i j)) * ι g) ^ n₂ = Ψ (toField hh b) * ι s ^ n₂ := by
          rw [hιs]
      _ = ι β := h'
  have hβ𝔪 : β ∉ 𝔪 := by
    intro hbm
    have h' := congrArg (awayToResidue (k := k) 𝔪 hs) hβ
    rw [map_mul, awayToResidue_algebraMap, awayToResidue_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.2 hbm, ← hn₂, map_pow] at h'
    exact mul_ne_zero hQne (pow_ne_zero _ (mk_ne_zero_of_not_mem 𝔪 hs)) h'
  
  have hw𝔪 : d.hom (unitElement S i j) * g * β ∉ 𝔪 := by
    intro hm
    rcases hprime.mem_or_mem hm with h' | h'
    · rcases hprime.mem_or_mem h' with h'' | h''
      exacts [hu𝔪 h'', hg𝔪 h'']
    · exact hβ𝔪 h'
  have hw0 : d.hom (unitElement S i j) * g * β ≠ 0 := fun h0 => hw𝔪 (h0 ▸ 𝔪.zero_mem)
  have hιw : ι (d.hom (unitElement S i j) * g * β) ≠ 0 := fun h0 => hw0 (hι (by rw [h0, map_zero]))
  refine ⟨d.hom (unitElement S i j) * g * β, ⟨a, n₁ * (n₂ + 1) + n₂ + 1, n₂ + 1, 1, hw0,
    ⟨h, hh, φb, 𝔞f h, 𝔟f h, b, hb, n, jj, nf, hstd⟩, ?_, ?_, ?_, ?_⟩, hw𝔪⟩
  · rw [hfd, hsd, map_mul, map_mul, ← hB, ← hH]
    ring
  · refine inv_mem_away_of_mul_eq ι hιw (g * β) ?_
    rw [map_mul, map_mul, map_mul]
    ring
  · rw [hfd]
    refine inv_mem_away_of_mul_eq ι hιw (d.hom (unitElement S i j) ^ (n₁ + 1) * β) ?_
    rw [map_mul, map_mul, map_mul, map_pow, ← hH]
    ring
  · rw [hsd]
    refine inv_mem_away_of_mul_eq ι hιw ((d.hom (unitElement S i j) * g) ^ (n₂ + 1)) ?_
    have e1 : ι ((d.hom (unitElement S i j) * g) ^ (n₂ + 1)) = (ι (d.hom (unitElement S i j)) * ι g) ^ (n₂ + 1) := by
      rw [map_pow, map_mul]
    have e2 : ι (d.hom (unitElement S i j) * g * β) = ι (d.hom (unitElement S i j)) * ι g * ι β := by
      rw [map_mul, map_mul]
    rw [e1, e2]
    linear_combination (ι (d.hom (unitElement S i j)) * ι g) * hB

variable {d ι Fr Ψ} in
include hι in
theorem exists_cover [IsDomain B] (hFr : FractionCompatibility d ι Fr) (hΨ : CoordinateCompatibility d ι Fr Ψ) (D : S.PatchAtlas) (hL : S.SmoothChartsExist)
    (hC : D.IsCovering) :
    ∃ (N : ℕ) (pa : Fin N → Fin D.numPatches) (w : Fin N → B) (e₁ e₂ e₃ : Fin N → ℕ),
      Ideal.span (Set.range w) ⊔ Ideal.span {d.hom TA.embeddingData.parameter} = ⊤ ∧
      ∀ x, w x ≠ 0 ∧ IsPatch D (pa x) ∧
        ι (w x) = ι (d.hom (unitElement S i j)) ^ e₁ x * Ψ (D.firstDenominator (pa x)) ^ e₂ x * Ψ (D.secondDenominator (pa x)) ^ e₃ x ∧
        (ι (d.hom (unitElement S i j)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (w x)) ∧
        (Ψ (D.firstDenominator (pa x)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (w x)) ∧
        (Ψ (D.secondDenominator (pa x)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (w x)) := by
  classical
  have htop : Ideal.span {w | GoodElement d ι Ψ D w} ⊔ Ideal.span {d.hom TA.embeddingData.parameter} = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    have hT : d.hom TA.embeddingData.parameter ∈ 𝔪 :=
      hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
    obtain ⟨w, hw, hw𝔪⟩ := exists_good_element hι hFr hΨ D hL hC 𝔪 hT
    exact hw𝔪 (hle (Ideal.mem_sup_left (Ideal.subset_span hw)))
  have h1 : (1 : B) ∈ Ideal.span {w | GoodElement d ι Ψ D w} ⊔ Ideal.span {d.hom TA.embeddingData.parameter} := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨F, hFsub, hxF⟩ := Submodule.mem_span_finite_of_mem_span hx
  have hgood : ∀ x : Fin F.card, ∃ (a : Fin D.numPatches) (e₁ e₂ e₃ : ℕ), (F.equivFin.symm x : B) ≠ 0 ∧ IsPatch D a ∧
      ι (F.equivFin.symm x : B) = ι (d.hom (unitElement S i j)) ^ e₁ * Ψ (D.firstDenominator a) ^ e₂ *
        Ψ (D.secondDenominator a) ^ e₃ ∧
      (ι (d.hom (unitElement S i j)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range
        (ι (F.equivFin.symm x : B)) ∧
      (Ψ (D.firstDenominator a))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range
        (ι (F.equivFin.symm x : B)) ∧
      (Ψ (D.secondDenominator a))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range
        (ι (F.equivFin.symm x : B)) :=
    fun j' => hFsub (F.equivFin.symm j').2
  choose pa e₁ e₂ e₃ hspec using hgood
  refine ⟨F.card, pa, fun x => (F.equivFin.symm x : B), e₁, e₂, e₃, ?_, hspec⟩
  have hrange : Set.range (fun x => (F.equivFin.symm x : B)) = ↑F := by
    ext z
    constructor
    · rintro ⟨j', rfl⟩
      exact (F.equivFin.symm j').2
    · intro hz
      exact ⟨F.equivFin ⟨z, hz⟩, by simp⟩
  rw [hrange, Ideal.eq_top_iff_one, ← hxy]
  exact Submodule.add_mem_sup hxF hy

end ChartCover

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
