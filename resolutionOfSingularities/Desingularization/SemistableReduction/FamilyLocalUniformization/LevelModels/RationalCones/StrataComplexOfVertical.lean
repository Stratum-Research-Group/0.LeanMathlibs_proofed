import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.VerticalBaseChange
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem eq_of_forall_isUnitIn_monomial_iff {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (π : Desingularization.LogRegularModels.IdealSheaf k K) {S η : Subalgebra k K}
    (hSl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (hη : η ∈ Desingularization.LogRegularModels.spec S) (hS : Desingularization.LogRegularModels.nonUnits S ⊆ Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.nonUnits S ∩ Desingularization.LogRegularModels.monomials π S))
    (hu : ∀ m ∈ Desingularization.LogRegularModels.monomials π S, Desingularization.LogRegularModels.IsUnitIn η m ↔ Desingularization.LogRegularModels.IsUnitIn S m) : η = S := by
  have hηl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra η := (hB.spec_iff.1 hη).1
  have hle : S ≤ η := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hη
  have hdom : Desingularization.LogRegularModels.Dominates η S := by
    refine ⟨hle, fun x hx => ?_⟩
    obtain ⟨hxS, N, hN⟩ := hS hx
    have h1 : x ^ N ∈ Desingularization.LogRegularModels.spanIn η (Desingularization.LogRegularModels.nonUnits η) := by
      refine Submodule.span_mono ?_ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.spanIn_subset_of_le hle _ hN)
      rintro m ⟨hm1, hm2⟩
      exact ⟨hle hm1.1, fun h => hm1.2 ((hu m hm2).1 h)⟩
    rw [hB.nonU_add hηl] at h1
    refine ⟨hle hxS, fun hxu => h1.2 ?_⟩
    exact ⟨η.pow_mem hxu.1 N, pow_ne_zero N hxu.2.1, by rw [← inv_pow]; exact η.pow_mem hxu.2.2 N⟩
  obtain ⟨R0, -, huniq⟩ := hB.centre hηl hle
  rw [huniq η ⟨hη, le_rfl, fun _ h => h⟩, huniq S ⟨hB.self hSl, hdom⟩]

theorem exists_isConicalPolyhedralComplex_strata_of_exists_isVertical (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) (L₂ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L₂ V) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hGL : ∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L₂ R)
    (hne : ∃ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    ∃ (n : ℕ) (st : Fin n → Subalgebra g.vE.integer K) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)),
      Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r Vc ℓ le gm ∧ Function.Injective st ∧
      (∀ j, st j ∈ V ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g (st j) ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g (st j) = st j) ∧
      (∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ j, st j = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) ∧
      (∀ j, (∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ∀ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j),
          ev j (m * m') = ev j m + ev j m' ∧ (ev j m = ev j m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (st j) (m / m'))) ∧
        (∀ φ, ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ∃ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), φ = ev j m - ev j m') ∧
        (∀ φ, (∀ w ∈ Vc j, 0 ≤ φ w) ↔ ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ev j m = φ) ∧
        ℓ j = ev j (L₂.incl L₂.formUniformizer)) ∧
      (∀ j j', le j' j ↔ st j ≤ st j') ∧
      (∀ j j', le j' j → ∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ∀ w, ev j m (gm j' j w) = ev j' m w) := by
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  have hVar := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.varietyProperties kk p
  have hI := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.idealSheafProperties kk p
  obtain ⟨hvert, hG, hrad, hmono⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus_isGoodModelOver_of_hasLogCoordinatesAtLevel p L₂ V s hF hGL hne
  obtain ⟨n, st', r, Vc, ℓ, le, gm, ev', hinj, hrange, hCC, hle, hcell, hℓ, hcompat⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_isConicalPolyhedralComplex_strata (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.localToricStructure kk p) hI hG L₂.formUniformizer hrad hmono
  have hpull : ∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L₂.uniformizerIdeal R = L₂.uniformizerIdeal R := fun R hR => hI.pull_self hG.1 hG.2.1 hR
  have hMono : ∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L₂.uniformizerIdeal) R = Desingularization.LogRegularModels.monomials L₂.uniformizerIdeal R := by
    intro R hR; unfold Desingularization.LogRegularModels.monomials; rw [hpull R hR]
  have hst' : ∀ j, st' j ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L₂.uniformizerIdeal) (st' j) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn (st' j) L₂.formUniformizer := by
    intro j
    have h1 : st' j ∈ {η | η ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.strata (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L₂.uniformizerIdeal) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn η L₂.formUniformizer} := hrange ▸ ⟨j, rfl⟩
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hlift : ∀ j, ∃ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ st' j = L₂.comapSubalgebra R := fun j =>
    s.vert _ (hst' j).1.1 ⟨s.pin _ (hst' j).1.1, (hst' j).2.2⟩
  choose st hstV hstv hstd using hlift
  have hPt : ∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → R = L₂.baseChangeLocalization (L₂.comapSubalgebra R) := fun R hR hv => s.lev R hR hv
  have hIsPt : ∀ R ∈ V, ∀ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₂ ≤ L' → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L'.comapSubalgebra R) := fun R hR L' hL' =>
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem (hSp kk g K L' V hV (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' s.cov)).some.var ((hSp kk g K L' V hV (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' s.cov)).some.sub R hR)
  have hstr : ∀ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g (st j) = st j := by
    intro j
    obtain ⟨η, hηspec, -, hunits, hup, -, -⟩ :=
      hSD p kk g K L₂ (st j) hF (hstv j) (s.lev _ (hstV j) (hstv j)) (hGL _ (hstV j) (hstv j)) (hIsPt _ (hstV j))
    have hSpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L₂.comapSubalgebra (st j)) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem s.var (s.sub _ (hstV j))
    have hs2 := (hst' j).2.1.2
    rw [hMono _ (hst' j).1, hstd j] at hs2
    have : η = L₂.comapSubalgebra (st j) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_of_forall_isUnitIn_monomial_iff hB L₂.uniformizerIdeal (hB.pt hSpt).1 hηspec hs2 hunits
    rw [hup, this]; exact (hPt _ (hstV j) (hstv j)).symm
  have hall : ∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ j, st j = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R := by
    intro R hR hv
    obtain ⟨η, hηspec, hηS, -, hup, hdn, hV'⟩ := hSD p kk g K L₂ R hF hv (s.lev R hR hv) (hGL R hR hv) (hIsPt R hR)
    have hηX : η ∈ s.𝒳 := ((hVar.gen s.var (s.sub R hR)).1 hηspec).1
    have hηG : η ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s := ⟨hηX, hηS.1⟩
    have hηP : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L₂.uniformizerIdeal) η := by
      refine ⟨?_, ?_⟩
      · unfold Desingularization.LogRegularModels.IsLogRegular; rw [hpull η hηG]; exact hηS.1
      · rw [hMono η hηG]; exact hηS.2
    have hηv : ¬ Desingularization.LogRegularModels.IsUnitIn η L₂.formUniformizer := by
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits_comapSubalgebra_of_isVertical L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) hV'
      rw [hdn] at this; exact this.2
    have hmem : η ∈ Set.range st' := by rw [hrange]; exact ⟨⟨hηG, hηP⟩, hηv⟩
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_⟩
    rw [hup, ← hj, hstd j]; exact hPt _ (hstV j) (hstv j)
  have hinjst : Function.Injective st := by
    intro j j' h
    apply hinj
    rw [hstd j, hstd j', h]
  let ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ) := fun j m =>
    if h : ∃ m₀, L₂.incl m₀ = m then ev' j h.choose else 0
  have hev : ∀ j m₀, ev j (L₂.incl m₀) = ev' j m₀ := by
    intro j m₀
    have h : ∃ m₁, L₂.incl m₁ = L₂.incl m₀ := ⟨m₀, rfl⟩
    show (if h : ∃ m₁, L₂.incl m₁ = L₂.incl m₀ then ev' j h.choose else 0) = _
    rw [dif_pos h, L₂.incl.injective h.choose_spec]
  have hLv : ∀ j m₀, L₂.incl m₀ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j) ↔ m₀ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L₂.uniformizerIdeal) (st' j) := by
    intro j m₀
    rw [hMono _ (hst' j).1, hstd j, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, m₀, rfl⟩⟩
  refine ⟨n, st, r, Vc, ℓ, le, gm, ev, hCC, hinjst, fun j => ⟨hstV j, hstv j, hstr j⟩, hall, fun j => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨hm, m₀, rfl⟩ _ ⟨hm', m₀', rfl⟩
    have h1 := (hLv j m₀).1 ⟨hm, m₀, rfl⟩
    have h2 := (hLv j m₀').1 ⟨hm', m₀', rfl⟩
    obtain ⟨ha, hb⟩ := (hcell j).1 m₀ h1 m₀' h2
    rw [← map_mul, hev, hev, hev, ← map_div₀]
    refine ⟨ha, hb.trans ⟨fun h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L₂ (st j) (hstd j ▸ h), fun h => hstd j ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding L₂ (st j) h⟩⟩
  · intro φ
    obtain ⟨m₀, h1, m₀', h2, rfl⟩ := (hcell j).2.1 φ
    exact ⟨_, (hLv j m₀).2 h1, _, (hLv j m₀').2 h2, by rw [hev, hev]⟩
  · intro φ
    rw [(hcell j).2.2 φ]
    constructor
    · rintro ⟨m₀, h1, rfl⟩
      exact ⟨_, (hLv j m₀).2 h1, hev j m₀⟩
    · rintro ⟨_, ⟨hm, m₀, rfl⟩, rfl⟩
      exact ⟨m₀, (hLv j m₀).1 ⟨hm, m₀, rfl⟩, (hev j m₀).symm⟩
  · rw [hev, hℓ j]
  · intro j j'
    rw [hle j j']
    constructor
    · intro h
      rw [hPt _ (hstV j) (hstv j), ← hstd j]
      obtain ⟨C, -⟩ := hGL _ (hstV j') (hstv j')
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeLocalization_le_of_isVertical L₂ (st' j) (st j') (fun x hx => ?_) (hstv j') ⟨_, C.maxl.symm⟩
      have := h hx
      rw [hstd j'] at this; exact this
    · intro h x hx
      rw [hstd j] at hx
      rw [hstd j']
      exact h hx
  · rintro j j' hl _ ⟨hm, m₀, rfl⟩ w
    rw [hev, hev]
    exact hcompat j j' hl m₀ ((hLv j m₀).1 ⟨hm, m₀, rfl⟩) w
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
