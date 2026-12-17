import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.MonomialStratumSpan
import Desingularization.SemistableReduction.LevelModels.RationalCones.EtaleReduced
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def levelStratumIdealSet (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Set L.formField :=
  {x | ∃ h : x ∈ L.comapSubalgebra R, (⟨x, h⟩ : L.comapSubalgebra R) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R}

theorem mul_mem_levelStratumIdealSet (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {r x : L.formField} (hr : r ∈ L.comapSubalgebra R)
    (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R) : (r * x) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R := by
  obtain ⟨h, hm⟩ := hx
  exact ⟨(L.comapSubalgebra R).mul_mem hr h, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).mul_mem_left (⟨r, hr⟩ : L.comapSubalgebra R) hm⟩

theorem add_mem_levelStratumIdealSet (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {x y : L.formField} (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R)
    (hy : y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R) : (x + y) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R := by
  obtain ⟨h, hm⟩ := hx
  obtain ⟨h', hm'⟩ := hy
  exact ⟨(L.comapSubalgebra R).add_mem h h', (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).add_mem hm hm'⟩

theorem zero_mem_levelStratumIdealSet (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : 0 ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R :=
  ⟨(L.comapSubalgebra R).zero_mem, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).zero_mem⟩

theorem levelStratumIdealPrime_of_isPoint (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hGL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R)
    (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R := by
  classical
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield C.t ht
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  choose ys hys using hy
  choose Ws hWs using hW
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L R hF hV hP C he ys hys Ws hWs τ hτ
  have hFQ : (⊥ : AddSubmonoid (Fin C'.r → ℤ)) ≤ C'.Q := bot_le
  have hface : ∀ a ∈ C'.Q, ∀ b ∈ C'.Q, a + b ∈ (⊥ : AddSubmonoid (Fin C'.r → ℤ)) →
      a ∈ (⊥ : AddSubmonoid (Fin C'.r → ℤ)) := by
    intro a ha b hb hab
    rw [AddSubmonoid.mem_bot] at hab ⊢
    have hb' : b = -a := eq_neg_of_add_eq_zero_right hab
    have s0 : Fin C.m := ⟨0, Nat.pos_of_ne_zero (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.numVertices_ne_zero_of_isVertical R C hV)⟩
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_zero_of_mem_levelMonoid_of_neg_mem L.toDiscretelyValuedSubfield C.t τ hτ C.sharp s0 a ha (hb' ▸ hb)
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C'.bdry
  have hmR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀ ∈ L.comapSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha₀Q
  have hrad1 : Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := hrad
  let π₀ : Desingularization.LogRegularModels.IdealSheaf kk L.formField := fun R'' => Desingularization.LogRegularModels.spanIn R'' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}
  have hrad0 : Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (π₀ (L.comapSubalgebra R)) :=
    hrad1.trans (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.rad_spanIn (L.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}).symm
  let C₀ : Desingularization.LogRegularModels.LogCoordinates (L.comapSubalgebra R) (π₀ (L.comapSubalgebra R)) := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.logCoordOfRadEq C' hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  have hpt' : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R) := ⟨A₀, hA₀, hRA₀⟩
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) π₀ {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, (a₀' : Fin C'.r → ℤ), (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) C'.e C'.Q C'.y C'.W a₀')⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p L.formField π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) (L.comapSubalgebra R) hA₁.1 hRA₁
      ⟨{Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  set A := Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s with hAdef
  obtain ⟨-, -, -, -, ⟨hPA, hE⟩, hind, -⟩ := hLC
  clear_value A
  obtain ⟨q₀, hq₀, hRq⟩ := hRA
  have hAR : (A : Set L.formField) ⊆ L.comapSubalgebra R := by
    intro x hx; rw [hRq]; exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hinvR : ∀ t : A, t ∉ q₀ → ((t : L.formField))⁻¹ ∈ L.comapSubalgebra R := by
    intro t ht; rw [hRq]; exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨t, ht, rfl⟩)
  have hfrac : ∀ x ∈ L.comapSubalgebra R, ∃ a t : A, t ∉ q₀ ∧ x = (a : L.formField) / t := by
    intro x hx; rw [hRq] at hx; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_localizationAt A q₀ hq₀ hx
  have hne : ∀ t : A, t ∉ q₀ → (t : L.formField) ≠ 0 := fun t ht => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem ht
  have hq₀mul : ∀ t t' : A, t ∉ q₀ → t' ∉ q₀ → t * t' ∉ q₀ := fun t t' ht ht' h =>
    (hq₀.mem_or_mem h).elim ht ht'
  set P₀ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) C'.e C'.Q C'.y C'.W with hP₀def
  have hPA' : P₀ ≤ A := hPA
  letI : Algebra P₀ A := (Subalgebra.inclusion hPA').toRingHom.toAlgebra
  haveI : Algebra.Etale P₀ A := hE
  have hind' : LinearIndependent kk (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.monomialFamily C'.e C'.Q C'.y C'.W) := hind
  set pF := RingHom.ker (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.faceProjectionRingHom hind' hFQ hface) with hpFdef
  haveI : pF.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ a (ha : a ∈ C'.Q), (⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.laurentMonomial_mem_monomialSubalgebra kk C'.e C'.Q C'.y C'.W ha⟩ : P₀) ∈ pF ↔
      a ∉ (⊥ : AddSubmonoid (Fin C'.r → ℤ)) := by
    intro a ha
    rw [RingHom.mem_ker]
    have h := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.faceProjection_monomialFamily_eq_or hind' ⊥ (⟨a, ha⟩, 0)
    have h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.monomialFamily C'.e C'.Q C'.y C'.W (⟨a, ha⟩, 0) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.monomialFamily]
    rw [h1] at h
    show Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.faceProjection hind' ⊥ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a) = 0 ↔ a ∉ (⊥ : AddSubmonoid (Fin C'.r → ℤ))
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h3]; exact ⟨fun h => absurd h (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.laurentMonomial_ne_zero C'.e a), fun h => absurd h2 h⟩
    · rw [h3]; exact ⟨fun _ => h2, fun _ => rfl⟩
  have hspan : pF ≤ Ideal.span (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.nonFaceMonomials kk C'.e C'.Q C'.y C'.W ⊥) := by
    intro x hx
    have h0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.faceProjection hind' ⊥ (x : L.formField) = 0 := hx
    have h := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.sub_faceProjection_mem_map_span_nonFaceMonomials hind' (F := ⊥) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.mem_span_monomialFamily_of_mem kk C'.e C'.Q C'.y C'.W x.2)
    rw [h0, sub_zero] at h
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 h
    have : z = x := Subtype.ext hzx
    subst this; exact hz
  set I := pF.map (algebraMap P₀ A) with hIdef
  have hIrad : I.IsRadical := Desingularization.SemistableReduction.LevelSubrings.EtaleReduced.map_isRadical_of_etale pF
  have hpiR : L.uniformizerIdeal (L.comapSubalgebra R) ⊆ L.comapSubalgebra R := by
    intro x hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [Subalgebra.smul_def]; exact (L.comapSubalgebra R).mul_mem b.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits L hV).1
  have hmonoP : ∀ a ∈ C'.Q, a ≠ 0 → (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R := by
    intro a ha ha0
    obtain ⟨hM, hN⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monoidMonomialsAreMonomial kk p L.formField L.uniformizerIdeal (L.comapSubalgebra R) hpt' hpiR C' a ha
    exact ⟨hM.1, Ideal.subset_span ⟨hM, (hN.2 ha0).2⟩⟩
  have K1 : ∀ z : A, z ∈ I → (z : L.formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R := by
    intro z hz
    have hz' : z ∈ Ideal.span ((algebraMap P₀ A) '' (pF : Set P₀)) := hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      show (w : L.formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealSet L R
      have hw' := hspan hw
      clear hw
      induction hw' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, haF, hxa⟩ := hx
        rw [hxa]; exact hmonoP a ha (by simpa using haF)
      | zero => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.zero_mem_levelStratumIdealSet L R
      | add x y _ _ hx hy => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_levelStratumIdealSet L R hx hy
      | smul c x _ hx => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_levelStratumIdealSet L R (hAR (hPA' c.2)) hx
    | zero => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.zero_mem_levelStratumIdealSet L R
    | add x y _ _ hx hy => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_levelStratumIdealSet L R hx hy
    | smul c x _ hx => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_levelStratumIdealSet L R (hAR c.2) hx
  have K2 : ∀ m : L.comapSubalgebra R, m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R → ∃ t : A, t ∉ q₀ ∧ ∃ w : A, w ∈ I ∧ (w : L.formField) = m * t := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨hmM, hmU⟩ := hm
      obtain ⟨a, ha, hu⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p L.formField L.uniformizerIdeal (L.comapSubalgebra R) hpt' C' m hmM
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hmU
        have e : (m : L.formField) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e 0 = m := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
        rw [e] at hu; exact hu
      obtain ⟨b, t, ht, hbt⟩ := hfrac _ hu.1
      have hmono0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a ≠ 0 := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.laurentMonomial_ne_zero C'.e a
      refine ⟨t, ht, b * algebraMap P₀ A ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.laurentMonomial_mem_monomialSubalgebra kk C'.e C'.Q C'.y C'.W ha⟩,
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ((hmem a ha).2 (by simpa using ha0))), ?_⟩
      have ht0 := hne t ht
      have e2 : (b : L.formField) = (m : L.formField) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a * t := by rw [hbt]; field_simp
      show (b : L.formField) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a = m * t
      rw [e2]; field_simp
    | zero => exact ⟨1, (Ideal.ne_top_iff_one _).1 hq₀.ne_top, 0, I.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨t₁, ht₁, w₁, hw₁, e₁⟩ := hx
      obtain ⟨t₂, ht₂, w₂, hw₂, e₂⟩ := hy
      refine ⟨t₁ * t₂, hq₀mul _ _ ht₁ ht₂, w₁ * t₂ + w₂ * t₁,
        I.add_mem (I.mul_mem_right _ hw₁) (I.mul_mem_right _ hw₂), ?_⟩
      push_cast; rw [e₁, e₂]; ring
    | smul r x _ hx =>
      obtain ⟨t, ht, w, hw, e⟩ := hx
      obtain ⟨c, t', ht', hct⟩ := hfrac _ r.2
      refine ⟨t * t', hq₀mul _ _ ht ht', c * w, I.mul_mem_left _ hw, ?_⟩
      have ht0 := hne t' ht'
      show (c : L.formField) * w = (r : L.formField) * x * (t * t')
      rw [e, hct]; field_simp
  have hRad : ∀ x : L.comapSubalgebra R, ∀ n : ℕ, x ^ n ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R → x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R := by
    intro x n hxn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero] at hxn
      rw [(Ideal.eq_top_iff_one _).2 hxn]; exact Submodule.mem_top
    obtain ⟨t, ht, w, hw, hwe⟩ := K2 _ hxn
    obtain ⟨a, s', hs', hx⟩ := hfrac _ x.2
    have hs0 := hne s' hs'
    have hat : (a * t) ^ n ∈ I := by
      have e : (a * t) ^ n = w * s' ^ n * t ^ (n - 1) := by
        apply Subtype.ext
        push_cast
        rw [hwe]
        have hxa : (a : L.formField) = (x : L.formField) * s' := by rw [hx]; field_simp
        rw [hxa]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      rw [e]; exact I.mul_mem_right _ (I.mul_mem_right _ hw)
    have hat' : a * t ∈ I := hIrad ⟨n, hat⟩
    obtain ⟨h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_levelStratumIdealSet L R (hinvR _ (hq₀mul _ _ hs' ht)) (K1 _ hat')
    have e : ((s' * t : A) : L.formField)⁻¹ * ((a * t : A) : L.formField) = x := by
      have := hne t ht
      push_cast; rw [hx]; field_simp
    have : (⟨_, h1⟩ : L.comapSubalgebra R) = x := Subtype.ext e
    rw [← this]; exact h2
  obtain ⟨η₀, hη₀, hchar⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.radicalOfFaceComplementIsPrime kk p L.formField L.uniformizerIdeal (L.comapSubalgebra R) hpt' C' ⊥ hFQ hface
  obtain ⟨q, hq, rfl⟩ := hη₀
  have hle1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R ≤ q := by
    refine Ideal.span_le.2 ?_
    rintro m ⟨hmM, hmU⟩
    obtain ⟨a, ha, hu⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p L.formField L.uniformizerIdeal (L.comapSubalgebra R) hpt' C' m hmM
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hmU
      have e : (m : L.formField) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e 0 = m := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
      rw [e] at hu; exact hu
    have hnU := (hchar _ ⟨q, hq, rfl⟩).2 le_rfl a ha (by simpa using ha0)
    have hmq : (⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha⟩ : L.comapSubalgebra R) ∈ q := by
      by_contra hn
      exact hnU ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_localizationAt _ _ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.laurentMonomial_ne_zero C'.e a,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hn, rfl⟩)⟩
    have e : m = (⟨(m : L.formField) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a, hu.1⟩ : L.comapSubalgebra R) * ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha⟩ := by
      apply Subtype.ext; push_cast; field_simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.laurentMonomial_ne_zero C'.e a]
    rw [SetLike.mem_coe, e]; exact q.mul_mem_left _ hmq
  have hle2 : q ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R := by
    intro x hx
    by_contra hxP
    have hdisj : Disjoint ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R : Set (L.comapSubalgebra R))) (Submonoid.powers x) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨n, rfl⟩
      exact hxP (hRad x n hy)
    obtain ⟨p₁, hp₁, hPp₁, hdisj₁⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
    have hcond : ∀ a ∈ C'.Q, a ∉ (⊥ : AddSubmonoid (Fin C'.r → ℤ)) →
        ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra R) p₁) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a) := by
      intro a ha haF
      obtain ⟨h1, h2⟩ := hmonoP a ha (by simpa using haF)
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_isUnitIn_localizationAt_of_mem (L.comapSubalgebra R) p₁ hp₁ ⟨_, h1⟩ (hPp₁ h2)
    have hle := (hchar _ ⟨p₁, hp₁, rfl⟩).1 hcond
    have hqp := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FacePrimes.le_of_localization_le hq hle
    exact Set.disjoint_left.1 hdisj₁ (hqp hx) (Submonoid.mem_powers x)
  show (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).IsPrime
  rw [le_antisymm hle1 hle2]; exact hq

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
