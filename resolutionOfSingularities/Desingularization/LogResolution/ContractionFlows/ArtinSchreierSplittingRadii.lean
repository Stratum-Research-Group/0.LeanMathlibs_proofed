import Desingularization.LogResolution.ContractionFlows.ConstantMulRescaling
import Desingularization.LogResolution.ContractionFlows.TaylorShiftReparametrization
import Desingularization.LogResolution.ContractionFlows.ArtinSchreierSymmetry
import Desingularization.LogResolution.ContractionFlows.UniversalLeafDisc
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma exists_norm_coeff_le_of_hasBoundedCoeffs {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ m I, ‖coeff I (β' m)‖ ≤ Cb := by
  choose C hC using hβ'
  refine ⟨∑ m, max (C m) 0, Finset.sum_nonneg fun m _ => le_max_right _ _, fun m I => ?_⟩
  exact (hC m I).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun m => max (C m) 0) (fun m _ => le_max_right _ _) (Finset.mem_univ m)))

theorem artinSchreierSplitsOn_of_splitsOn_of_preservesLevels {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) (T : ArtinSchreierTower j P)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hββ : ∀ m, β m = subst (T.levelCoords p T.r) (β' m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {i : Fin j} {lam : P} (hlam : lam ≠ 0) {U : Fin j → PowerSeries P}
    (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0)
    {l : ℕ} (hl : l < T.r) {u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hG : IsUniversalLeaf (levelMap p T (l + 1) (T.r - (l + 1))) U u A) {d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0) (hvd : ∀ m, subst (T.v (l + 1)) (d m) = X m)
    (hdv : ∀ m, subst d (T.v (l + 1) m) = X m) {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hK : T.PreservesLevels p β g τ)
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1) {a a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀)
    (hτa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) = a m)
    (hxa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (T.levelCoords p (l + 1) m) = evalViaTaylorShift T₀ (u m))
    (hxa₀ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (T.levelCoords p (l + 1) m) = evalViaTaylorShift T₀' (u m)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) T₀ r → ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) T₀' r := by
  haveI : IsAlgClosed P := hM.ac
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hg, hτ, hβτ, hlev⟩ := hK
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  have hW : ∀ n m, CoeffNormLeOne (T.levelCoords p n m) ∧ constantCoeff (T.levelCoords p n m) = 0 :=
    fun n m => ⟨coeffNormLeOne_levelCoords hp T n m, constantCoeff_levelCoords hp T n m⟩
  have hinj : ∀ n, ∀ f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f' →
      subst (fun l => map (g : P →+* P) (T.levelCoords p n l)) f =
        subst (fun l => map (g : P →+* P) (T.levelCoords p n l)) f' → f = f' :=
    fun n f f' hf hf' h => eq_of_subst_eq_of_isArtinSchreierTower hTL hM (isArtinSchreierTower_map hTL hM (isArtinSchreierTower_levelCoords T n) g hg') hf hf' h
  obtain ⟨τl, hτl, hl1⟩ := hlev l (by omega)
  obtain ⟨τ1, hτ1, hl2⟩ := hlev (l + 1) (by omega)
  obtain ⟨τr, hτr, hl3⟩ := hlev T.r le_rfl
  have hG1 : ∀ m, CoeffNormLeOne (nextLevelMap p T l m) ∧ constantCoeff (nextLevelMap p T l m) = 0 :=
    fun m => ⟨coeffNormLeOne_nextLevelMap hp T l m, constantCoeff_nextLevelMap hp T l m⟩
  have hFs : ∀ m, CoeffNormLeOne (levelMap p T (l + 1) (T.r - (l + 1)) m) ∧
      constantCoeff (levelMap p T (l + 1) (T.r - (l + 1)) m) = 0 :=
    fun m => ⟨coeffNormLeOne_levelMap hp T _ _ m, constantCoeff_levelMap hp T _ _ m⟩
  have hWr : ∀ m, T.levelCoords p T.r m = subst (T.levelCoords p (l + 1)) (levelMap p T (l + 1) (T.r - (l + 1)) m) := fun m => by
    rw [← levelCoords_add_eq_subst_levelMap hp T]; congr 1; omega
  have c1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τl (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) m) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun n => map (g : P →+* P) (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) n)) (τ1 m) :=
    comp_eq_comp_map_of_conj_subst (hW l) hg' (hinj l) hG1 hτ hτl hτ1 hl1 (fun m => hl2 m)
  have c2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ1 (levelMap p T (l + 1) (T.r - (l + 1)) m) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun n => map (g : P →+* P) (levelMap p T (l + 1) (T.r - (l + 1)) n)) (τr m) :=
    comp_eq_comp_map_of_conj_subst (hW (l + 1)) hg' (hinj (l + 1)) hFs hτ hτ1 hτr hl2 (fun m => by
      rw [← hWr m, hl3 m]; congr 1; funext n; rw [hWr n])
  have c3' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τr (β' m) = map (g : P →+* P) (β' m) :=
    comp_eq_map_of_comp_subst_eq_map (hW T.r) hg' (hinj T.r) hβ' hτ hτr hl3 (fun m => by rw [← hββ m]; exact hβτ m)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_coeff_le_of_hasBoundedCoeffs hβ'
  obtain ⟨κ, hκn⟩ := hM.onto (1 / (Cb + 1)) (by positivity)
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hκn
    have : (0 : ℝ) < 1 / (Cb + 1) := by positivity
    linarith
  have hgκ : g κ ≠ 0 := by intro h; exact hκ0 (g.injective (by rw [h, map_zero]))
  have hκC : ‖κ‖ * Cb ≤ 1 := by
    rw [hκn, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  set B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => C κ * β' m with hB
  have hBI : ∀ m, CoeffNormLeOne (B m) := coeffNormLeOne_C_mul_of_norm_mul_le_one hCb hκC hCb0
  have hν : ‖κ / g κ‖ = 1 := by rw [norm_div, hg, div_self (norm_ne_zero_iff.2 hκ0)]
  have c3 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τr (B m) = C (κ / g κ) * map (g : P →+* P) (B m) := comp_C_mul_eq_of_comp_eq_map hgκ c3'
  have hlineB := subst_C_mul_eq_constantCoeff_add_X (fun m => (hU m).2) (κ := κ) hline
  have hjac : ∀ y : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian B) ≠ 0 := fun y hy => by
    obtain ⟨a'', ha'', hay⟩ := exists_evalTsum_eq_of_isArtinSchreierTower hTL hM (isArtinSchreierTower_levelCoords (p := p) T T.r) hy
    have := evalTsum_jacobian_ne_zero_of_hasConstantNorm (hW T.r) hβ' (by
      rw [show (fun m => subst (T.levelCoords p T.r) (β' m)) = β from funext fun m => (hββ m).symm]
      exact hJ) ha''
    rw [show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a'' (T.levelCoords p T.r m)) = y from funext hay] at this
    exact evalTsum_jacobian_C_mul_ne_zero hy hκ0 hβ' this
  have hL0 := isUniversalLeafDisc_of_isUniversalLeaf (fun m => (hFs m).2) (fun m => (hU m).2) hG
  have hx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (evalViaTaylorShift T₀' (u l))) (τ1 m) = evalViaTaylorShift T₀ (u m) := fun m => by
    have := evalTsum_eq_of_comp_eq_subst_map hg hτ hτ1 (hW (l + 1)) hl2 ha₀ ha hτa m
    rw [← hxa m, ← this]; congr 1; funext n; rw [hxa₀ n]
  obtain ⟨θ, hθI, hθ0, hθu⟩ := exists_reparam_taylorShiftSubConst_of_symmetry hFs hBI (mul_ne_zero hκ0 hlam) hν hU hlineB
    hL0.2.2.2.2.2.1 hG hg hτ1 hτr c2 c3 hjac h0 h0' hx
  set z : Fin j → P := fun n => Desingularization.NonarchimedeanAnalysis.evalTsum a (T.levelCoords p l n)
  set z' : Fin j → P := fun n => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (T.levelCoords p l n)
  have hzx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) m) = evalViaTaylorShift T₀ (u m) := fun m => by
    rw [← hxa m, levelCoords_succ, evalTsum_subst ha (hW l) (hG1 m).1]; rfl
  have hzx' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) m) = evalViaTaylorShift T₀' (u m) := fun m => by
    rw [← hxa₀ m, levelCoords_succ, evalTsum_subst ha₀ (hW l) (hG1 m).1]; rfl
  have hτz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun n => g (z' n)) (τl m) = z m := evalTsum_eq_of_comp_eq_subst_map hg hτ hτl (hW l) hl1 ha₀ ha hτa
  exact artinSchreierSplitsOn_of_symmetry (fun m => ⟨coeffNormLeOne_levelMaps T (l + 1) m, constantCoeff_levelMaps T (l + 1) m⟩) hd hvd hdv (T.π_lt l).2
    (T.π_lt l).1 hG.1 hg hτl hτ1 c1 h0 h0' (inOpenUnitPolydisc_evalTsum ha (hW l)) (inOpenUnitPolydisc_evalTsum ha₀ (hW l)) hzx hzx' hτz
    hθI hθ0 hθu hr0 hr1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem finite_setOf_artinSchreierSplitsOn_radii {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) (T : ArtinSchreierTower j P)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hββ : ∀ m, β m = subst (T.levelCoords p T.r) (β' m))
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (hFO : T.HasFiniteOrbits p β) {i : Fin j} {lam : P} (hlam : lam ≠ 0)
    {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0)
    {l : ℕ} (hl : l < T.r) {u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hG : IsUniversalLeaf (levelMap p T (l + 1) (T.r - (l + 1))) U u A) {d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0) (hvd : ∀ m, subst (T.v (l + 1)) (d m) = X m)
    (hdv : ∀ m, subst d (T.v (l + 1) m) = X m) :
    {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧
      R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) e₀ r}}.Finite := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hW : ∀ n m, CoeffNormLeOne (T.levelCoords p n m) ∧ constantCoeff (T.levelCoords p n m) = 0 :=
    fun n m => ⟨coeffNormLeOne_levelCoords hp T n m, constantCoeff_levelCoords hp T n m⟩
  set Rs : P → Set ℝ := fun e₀ => {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) e₀ r}
    with hRs
  have hx : ∀ e₀ : P, ‖e₀‖ < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => evalViaTaylorShift e₀ (u m) :=
    fun e₀ h m => (coeffNormLeOne_taylorShiftSubConst h (hG.1 m).1).2.2.2 (hG.1 m).2
  have hpt : ∀ e₀ : P, ∃ a : Fin j → P, ‖e₀‖ < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (T.levelCoords p (l + 1) m) = evalViaTaylorShift e₀ (u m) :=
    fun e₀ => by
      by_cases h : ‖e₀‖ < 1
      · obtain ⟨a, ha, haz⟩ := exists_evalTsum_eq_of_isArtinSchreierTower hTL hM (isArtinSchreierTower_levelCoords (p := p) T (l + 1)) (hx e₀ h)
        exact ⟨a, fun _ => ⟨ha, haz⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  choose pt hpt using hpt
  set L : Set (Fin j → P) := {a | ∃ e₀ : P, ‖e₀‖ < 1 ∧ pt e₀ = a} with hL
  obtain ⟨S, hSf, hSL, hS⟩ := hFO L (fun a ⟨e₀, he, hae⟩ => hae ▸ (hpt e₀ he).1)
  have key : ∀ e₀ e₀' : P, ‖e₀‖ < 1 → ‖e₀'‖ < 1 → ∀ (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), T.PreservesLevels p β g τ →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (pt e₀' l)) (τ m) = pt e₀ m) → Rs e₀ = Rs e₀' := by
    intro e₀ e₀' h h' g τ hK hτa
    obtain ⟨τ₂, hK₂, hinv⟩ := exists_preservesLevels_symm hβ hK hW
    have hτa₂ := hinv (pt e₀') (pt e₀) (hpt e₀' h').1 (hpt e₀ h).1 hτa
    ext r
    simp only [hRs, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r0, r1, hs⟩
      exact ⟨r0, r1, artinSchreierSplitsOn_of_splitsOn_of_preservesLevels hTL hM T hβ' hββ hJ hlam hU hline hl hG hd hvd hdv hK h h' (hpt e₀ h).1
        (hpt e₀' h').1 hτa (hpt e₀ h).2 (hpt e₀' h').2 r0 r1 hs⟩
    · rintro ⟨r0, r1, hs⟩
      exact ⟨r0, r1, artinSchreierSplitsOn_of_splitsOn_of_preservesLevels hTL hM T hβ' hββ hJ hlam hU hline hl hG hd hvd hdv hK₂ h' h (hpt e₀' h').1
        (hpt e₀ h).1 hτa₂ (hpt e₀' h').2 (hpt e₀ h).2 r0 r1 hs⟩
  classical
  let f : (Fin j → P) → Set ℝ := fun s =>
    if h : ∃ e₀ : P, ‖e₀‖ < 1 ∧ pt e₀ = s then Rs (Classical.choose h) else ∅
  refine (hSf.image f).subset ?_
  rintro R ⟨e₀, he₀, rfl⟩
  obtain ⟨a₀, ha₀S, g, τ, hK, hτa⟩ := hS (pt e₀) ⟨e₀, he₀, rfl⟩
  refine ⟨a₀, ha₀S, ?_⟩
  have hex : ∃ e₀' : P, ‖e₀'‖ < 1 ∧ pt e₀' = a₀ := hSL ha₀S
  simp only [f, dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  refine (key e₀ _ he₀ h1 g τ hK ?_).symm
  rw [h2]; exact hτa

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
