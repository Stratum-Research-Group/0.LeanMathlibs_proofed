import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueChartCommutation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def UnitRadiusPointGeometry (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (ρo : L.baseChangePoint ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j)
    (tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X) (m' : Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X),
    VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsResidueMapExtension L ξ ρ ρo → F'.X = normalizedResidueSpace Y ρ → (∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R') →
    InducesReducedPresentation ρ A.c.tor tor' → m ∈ A.c.M → InducesFamily A L Y ρ F' m m' →
    ∀ R' ∈ F'.X, ∀ q' ∈ m'.presentationsAt R', ∀ R i, LiesOverLevelPoint Y ρ R' R → L.restrictSubalgebra (m.A i) ≤ R → InducesReducedPresentation ρ (m.p i) q' → Desingularization.LogRegularModels.IsUnitIn R' q'.T →
    (1 : K') ∈ F'.π R' ∧ Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs tor'.τ (R' : Set K') ∧ Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ (R' : Set K') ∧
    ∃ R₀ : Subalgebra g.vE.integer A.K, R₀ ≤ L.baseChangePoint ξ ∧ (∀ f : L.baseChangePoint ξ, (f : A.K) ∈ R₀ → ρo f ∈ R') ∧
      ∃ (c d : ℕ) (y : Fin c → L.baseChangePoint ξ) (W : Fin d → L.baseChangePoint ξ) (a : (Fin c ⊕ Fin d) → (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).σ),
        Algebra.trdeg kk K' = ((c + d : ℕ) : Cardinal) ∧ (∀ j, ((y j : L.baseChangePoint ξ) : A.K) ∈ R₀) ∧ (∀ j, ((W j : L.baseChangePoint ξ) : A.K) ∈ R₀) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (Matrix.det (Matrix.of fun j l => coeff (Finsupp.single (a l) 1)
          ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).τ (Sum.elim (fun j => ((y j : L.baseChangePoint ξ) : A.K)) (fun j => ((W j : L.baseChangePoint ξ) : A.K)) j))))

section
variable {Ξ K K' : Type u} [CommRing Ξ] [Field K] [Field K'] [Algebra kk K'] {k : Type u} [Field k] {vk : Valuation k ℝ≥0}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {ι : Ξ →+* K} {r : Ξ →+* K'}

theorem isInducedSeries_C : InducedSeries.IsInducedSeries ι r (fun f : K => (C f : MvPowerSeries Empty K)) (fun f : K' => (C f : MvPowerSeries Empty K')) :=
  fun f => ⟨C f, by simp, by simp⟩

theorem exists_coeff_composeList_pair_eq_of_isInduced {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hp : IsInducedPresentation ι r p p') (hq : IsInducedPresentation ι r q q') :
    ∃ E : (Desingularization.SemistableReduction.BallPresentations.composeList [p', q']).σ ≃ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).σ, ∀ f : Ξ, ∃ G : MvPowerSeries (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).σ Ξ,
      map ι G = (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).τ (ι f) ∧ ∀ d, coeff d ((Desingularization.SemistableReduction.BallPresentations.composeList [p', q']).τ (r f)) = r (coeff (Finsupp.equivMapDomain E d) G) := by
  rcases p' with ⟨N₁, τ₁, i₁, T₁, ε₁, f₁⟩
  rcases q' with ⟨N₂, τ₂, i₂, T₂, ε₂, f₂⟩
  obtain ⟨h1, -⟩ := id hp
  obtain ⟨h2, -⟩ := id hq
  dsimp only at h1 h2
  subst h1 h2
  rw [InducedSeries.isInducedPresentation_mk_iff] at hp hq
  have H := InducedSeries.IsInducedSeries.composeExpansions hp.2.2 (InducedSeries.IsInducedSeries.composeExpansions hq.2.2 (isInducedSeries_C (ι := ι) (r := r)))
  refine ⟨Equiv.refl _, fun f => ?_⟩
  obtain ⟨G, e1, e2⟩ := H f
  refine ⟨G, e1, fun d => ?_⟩
  erw [Finsupp.equivMapDomain_refl]
  have e3 := congrArg (coeff d) e2
  erw [coeff_map] at e3
  exact e3.symm
end

theorem radical_eq_subalgebra_of_one_mem {K : Type u} [Field K] [Algebra kk K] {R : Subalgebra kk K} {S : Set K}
    (h : (1 : K) ∈ S) : Desingularization.LogRegularModels.radical R S = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 1, ?_⟩⟩
  rw [pow_one]
  have h1 := Submodule.smul_mem (Submodule.span R S) (⟨f, hf⟩ : R) (Submodule.subset_span h)
  have e : ((⟨f, hf⟩ : R) • (1 : K)) = f := by rw [Subalgebra.smul_def]; simp
  rw [e] at h1
  exact h1

def fieldLogCoordOfRadEq {K : Type u} [Field K] [Algebra kk K] {R : Subalgebra kk K} {S S' : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R S)
    (h : Desingularization.LogRegularModels.radical R S = Desingularization.LogRegularModels.radical R S') : Desingularization.LogRegularModels.LogCoordinates R S' :=
  { c with bdry := by obtain ⟨a₀, h1, h2, h3⟩ := c.bdry; exact ⟨a₀, h1, h2, h.symm.trans h3⟩ }

theorem isLogSubmersive_congr_of_one_mem {K : Type u} [Field K] [Algebra kk K] {R : Subalgebra kk K} {s : Desingularization.SemistableReduction.BallPresentations.PowerSeriesMap K}
    (π π' : Desingularization.LogRegularModels.IdealSheaf kk K) (h : (1 : K) ∈ π R) (h' : (1 : K) ∈ π' R) (H : Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive π R s) : Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive π' R s := by
  obtain ⟨c, a, hu⟩ := H
  exact ⟨fieldLogCoordOfRadEq c (by rw [radical_eq_subalgebra_of_one_mem h, radical_eq_subalgebra_of_one_mem h']), a, hu⟩

theorem unitRadiusLogSubmersive_of_pointGeometry [Desingularization.PerfectBaseField kk] (hP : UnitRadiusPointGeometry g) (hO : ExistsResidueMapAndCenter g) : UnitRadiusLogSubmersive g := by
  classical
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' tor' M' h hρ hX hπ hti hM' m' hm' R' hR' q' hq' hu
  obtain ⟨ρo, hU, -⟩ := hO A L 𝔰 G Y ξ φ K' ρ h hρ
  obtain ⟨m, hm, hr⟩ := exists_mem_of_forall₂_of_mem_right hM' m' hm'
  obtain ⟨R, i, hb, hle, hi⟩ := hr.up R' hR' q' hq'
  obtain ⟨h1, hkt, hkq, R₀, h0, hR₀', c, d, y, W, a, htr, hy, hW, hdet⟩ :=
    hP A L 𝔰 G Y ξ φ K' ρ ρo F' tor' m m' h hρ hU hX hπ hti hm hr R' hR' q' hq' R i hb hle hi hu
  have hinj : Function.Injective (L.baseChangePoint ξ).val.toRingHom := fun _ _ e => Subtype.ext e
  obtain ⟨E, HE⟩ := exists_coeff_composeList_pair_eq_of_isInduced (isInducedPresentation_baseChangePoint hU hti) (isInducedPresentation_baseChangePoint hU hi)
  let x : Fin c ⊕ Fin d → L.baseChangePoint ξ := Sum.elim y W
  choose Gx hGx1 hGx2 using fun j => HE (x j)
  let Mξ : Matrix (Fin c ⊕ Fin d) (Fin c ⊕ Fin d) (L.baseChangePoint ξ) := Matrix.of fun j l => coeff (Finsupp.single (a l) 1) (Gx j)
  have hdetv : ((Matrix.det Mξ : L.baseChangePoint ξ) : A.K) = Matrix.det (Matrix.of fun j l => coeff (Finsupp.single (a l) 1)
      ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).τ (Sum.elim (fun j => ((y j : L.baseChangePoint ξ) : A.K)) (fun j => ((W j : L.baseChangePoint ξ) : A.K)) j))) := by
    rw [show ((Matrix.det Mξ : L.baseChangePoint ξ) : A.K) = (L.baseChangePoint ξ).val.toRingHom (Matrix.det Mξ) from rfl, RingHom.map_det]
    congr 1
    ext j l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Mξ]
    rw [← coeff_map, hGx1 j]
    rcases j with j | j <;> rfl
  have hUR' : Desingularization.LogRegularModels.IsUnitIn R' (ρo (Matrix.det Mξ)) :=
    IsInducedPresentation.isUnitIn_map (ι := (L.baseChangePoint ξ).val.toRingHom) (r := ρo) hinj (R := R₀) (R' := R') (fun z hz => ⟨⟨z, h0 hz⟩, rfl⟩)
      (fun z hz => hR₀' z hz) _ (by have e := hdet; rw [← hdetv] at e; exact e)
  have hxR : ∀ j, ρo (x j) ∈ R' := by
    rintro (j | j)
    · exact hR₀' _ (hy j)
    · exact hR₀' _ (hW j)
  obtain ⟨τ', hτ', hτ'm⟩ := (ChartAxioms.coeffSpanProperties kk).word_hom [tor', q']
  have hkw : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (Desingularization.SemistableReduction.BallPresentations.composeList [tor', q']).τ (R' : Set K') := (ChartAxioms.coeffSpanProperties kk).word_keeps _ R'.zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e <;> rw [e]
    exacts [hkt, hkq])
  have hkR' : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs τ' (R' : Set K') := fun f hf d => by rw [hτ']; exact hkw f hf d
  obtain ⟨cR⟩ := F'.reg R' hR' h1
  have hone : (1 : K') ∈ ((fun _ => ({1} : Set K')) : Desingularization.LogRegularModels.IdealSheaf kk K') R' := rfl
  have hgood : Desingularization.LogRegularModels.IsLogRegular (fun _ => ({1} : Set K')) R' := ⟨fieldLogCoordOfRadEq cR (by rw [radical_eq_subalgebra_of_one_mem h1, radical_eq_subalgebra_of_one_mem hone])⟩
  have hsub := ChartAxioms.logSubmersiveOfIsUnitLogJacobian kk (fun _ => ({1} : Set K')) R' (Desingularization.SemistableReduction.BallPresentations.composeList [tor', q']) τ' (fun j => ρo (x j)) (fun _ => false)
    (fun l => E.symm (a l)) (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem F'.var hR') hgood (by rintro z rfl; exact R'.one_mem) ⟨1, rfl, one_ne_zero⟩
    hτ' hτ'm hkR' ?_ ?_ ?_ ?_
  · refine isLogSubmersive_congr_of_one_mem _ _ hone ?_ hsub
    exact Submodule.subset_span ⟨R', hR', ⟨le_rfl, fun _ e => e⟩, h1⟩
  · rintro f rfl dd
    rw [radical_eq_subalgebra_of_one_mem (R := R') hone]
    exact hkR' 1 R'.one_mem dd
  · rw [htr, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  · intro j
    simp only [Bool.false_eq_true, if_false]
    exact hxR j
  · simp only [Bool.false_eq_true, if_false, hτ']
    convert hUR' using 1
    rw [RingHom.map_det]
    congr 1
    ext j l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Mξ]
    rw [hGx2 j, Finsupp.equivMapDomain_single, Equiv.apply_symm_apply]

end Desingularization.SemistableReduction.LevelIdeals
