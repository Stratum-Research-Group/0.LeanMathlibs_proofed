import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Scaling
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LinearTransfer
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RootTransfer
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LeafAutomorphism
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma exists_bound {β' : Fin j → series j P} (hβ' : ∀ m, IsBounded (β' m)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ m I, ‖coeff I (β' m)‖ ≤ Cb := by
  choose C hC using hβ'
  refine ⟨∑ m, max (C m) 0, Finset.sum_nonneg fun m _ => le_max_right _ _, fun m I => ?_⟩
  exact (hC m I).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun m => max (C m) 0) (fun m _ => le_max_right _ _) (Finset.mem_univ m)))

theorem forward_implication {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : towerOfExtensions.{u} p) (hM : IsMaximallyComplete P) (T : Twist j P)
    {β β' : Fin j → series j P} (hβ' : ∀ m, IsBounded (β' m)) (hββ : ∀ m, β m = subst (T.invariantDomain p T.r) (β' m))
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) {i : Fin j} {lam : P} (hlam : lam ≠ 0) {U : Fin j → PowerSeries P}
    (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0)
    {l : ℕ} (hl : l < T.r) {u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hG : IsAdmissible (truncatedSeries p T (l + 1) (T.r - (l + 1))) U u A) {d : Fin j → series j P}
    (hd : ∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0) (hvd : ∀ m, subst (T.v (l + 1)) (d m) = X m)
    (hdv : ∀ m, subst d (T.v (l + 1) m) = X m) {g : P ≃+* P} {τ : Fin j → series j P} (hK : T.IsInvariant p β g τ)
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1) {a a₀ : Fin j → P} (ha : IsInDomain a) (ha₀ : IsInDomain a₀)
    (hτa : ∀ m, evalAt (fun l => g (a₀ l)) (τ m) = a m)
    (hxa : ∀ m, evalAt a (T.invariantDomain p (l + 1) m) = valuation T₀ (u m))
    (hxa₀ : ∀ m, evalAt a₀ (T.invariantDomain p (l + 1) m) = valuation T₀' (u m)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    SplitsOn p (T.π l) (subst u (d (T.a l))) T₀ r → SplitsOn p (T.π l) (subst u (d (T.a l))) T₀' r := by
  haveI : IsAlgClosed P := hM.ac
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hg, hτ, hβτ, hlev⟩ := hK
  have hg' : iso (g : P →+* P) := fun x => hg x
  have hW : ∀ n m, IntegralityCondition (T.invariantDomain p n m) ∧ constantCoeff (T.invariantDomain p n m) = 0 :=
    fun n m => ⟨wittSeries_isIntegral hp T n m, wittSeries_constantCoeff hp T n m⟩
  have hinj : ∀ n, ∀ f f' : series j P, IsBounded f → IsBounded f' →
      subst (fun l => map (g : P →+* P) (T.invariantDomain p n l)) f =
        subst (fun l => map (g : P →+* P) (T.invariantDomain p n l)) f' → f = f' :=
    fun n f f' hf hf' h => subst_injective hTL hM (tower_map hTL hM (tower_wittSeries T n) g hg') hf hf' h
  obtain ⟨τl, hτl, hl1⟩ := hlev l (by omega)
  obtain ⟨τ1, hτ1, hl2⟩ := hlev (l + 1) (by omega)
  obtain ⟨τr, hτr, hl3⟩ := hlev T.r le_rfl
  have hG1 : ∀ m, IntegralityCondition (truncatedGraph p T l m) ∧ constantCoeff (truncatedGraph p T l m) = 0 :=
    fun m => ⟨correction_isIntegral hp T l m, correction_constantCoeff hp T l m⟩
  have hFs : ∀ m, IntegralityCondition (truncatedSeries p T (l + 1) (T.r - (l + 1)) m) ∧
      constantCoeff (truncatedSeries p T (l + 1) (T.r - (l + 1)) m) = 0 :=
    fun m => ⟨series_isIntegral hp T _ _ m, series_constantCoeff hp T _ _ m⟩
  have hWr : ∀ m, T.invariantDomain p T.r m = subst (T.invariantDomain p (l + 1)) (truncatedSeries p T (l + 1) (T.r - (l + 1)) m) := fun m => by
    rw [← wittSeries_series hp T]; congr 1; omega
  have c1 : ∀ m, comparison τl (Graph p (T.v (l + 1)) (T.a l) (T.π l) m) =
      comparison (fun n => map (g : P →+* P) (Graph p (T.v (l + 1)) (T.a l) (T.π l) n)) (τ1 m) :=
    conj_level (hW l) hg' (hinj l) hG1 hτ hτl hτ1 hl1 (fun m => hl2 m)
  have c2 : ∀ m, comparison τ1 (truncatedSeries p T (l + 1) (T.r - (l + 1)) m) =
      comparison (fun n => map (g : P →+* P) (truncatedSeries p T (l + 1) (T.r - (l + 1)) n)) (τr m) :=
    conj_level (hW (l + 1)) hg' (hinj (l + 1)) hFs hτ hτ1 hτr hl2 (fun m => by
      rw [← hWr m, hl3 m]; congr 1; funext n; rw [hWr n])
  have c3' : ∀ m, comparison τr (β' m) = map (g : P →+* P) (β' m) :=
    conj_beta (hW T.r) hg' (hinj T.r) hβ' hτ hτr hl3 (fun m => by rw [← hββ m]; exact hβτ m)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound hβ'
  obtain ⟨κ, hκn⟩ := hM.onto (1 / (Cb + 1)) (by positivity)
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hκn
    have : (0 : ℝ) < 1 / (Cb + 1) := by positivity
    linarith
  have hgκ : g κ ≠ 0 := by
    intro h
    exact hκ0 (g.injective (by rw [h, map_zero]))
  have hκC : ‖κ‖ * Cb ≤ 1 := by
    rw [hκn, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  set B : Fin j → series j P := fun m => C κ * β' m with hB
  have hBI : ∀ m, IntegralityCondition (B m) := scale_isIntegral hCb hκC hCb0
  have hν : ‖κ / g κ‖ = 1 := by rw [norm_div, hg, div_self (norm_ne_zero_iff.2 hκ0)]
  have c3 : ∀ m, comparison τr (B m) = C (κ / g κ) * map (g : P →+* P) (B m) := scale_conj hgκ c3'
  have hlineB := scale_line (fun m => (hU m).2) (κ := κ) hline
  have hjac : ∀ y : Fin j → P, IsInDomain y → evalAt y (jacobian B) ≠ 0 := fun y hy => by
    obtain ⟨a'', ha'', hay⟩ := tower_surjective hTL hM (tower_wittSeries (p := p) T T.r) hy
    have := jacobian_at_point (hW T.r) hβ'
      (by rw [show (fun m => subst (T.invariantDomain p T.r) (β' m)) = β from funext fun m => (hββ m).symm]; exact hJ) ha''
    rw [show (fun m => evalAt a'' (T.invariantDomain p T.r m)) = y from funext hay] at this
    exact eval_jacobian_C_mul hy hκ0 hβ' this
  have hL0 := isLeaf_of_isAdmissible (fun m => (hFs m).2) (fun m => (hU m).2) hG
  have hx : ∀ m, evalAt (fun l => g (valuation T₀' (u l))) (τ1 m) = valuation T₀ (u m) := fun m => by
    have := preserves_point hg hτ hτ1 (hW (l + 1)) hl2 ha₀ ha hτa m
    rw [← hxa m, ← this]; congr 1; funext n; rw [hxa₀ n]
  obtain ⟨θ, hθI, hθ0, hθu⟩ := transfer_of_linear hFs hBI (mul_ne_zero hκ0 hlam) hν hU hlineB hL0.2.2.2.2.2.1 hG hg
    hτ1 hτr c2 c3 hjac h0 h0' hx
  set z : Fin j → P := fun n => evalAt a (T.invariantDomain p l n)
  set z' : Fin j → P := fun n => evalAt a₀ (T.invariantDomain p l n)
  have hzx : ∀ m, evalAt z (Graph p (T.v (l + 1)) (T.a l) (T.π l) m) = valuation T₀ (u m) := fun m => by
    rw [← hxa m, wittSeries_succ, eval_subst ha (hW l) (hG1 m).1]; rfl
  have hzx' : ∀ m, evalAt z' (Graph p (T.v (l + 1)) (T.a l) (T.π l) m) = valuation T₀' (u m) := fun m => by
    rw [← hxa₀ m, wittSeries_succ, eval_subst ha₀ (hW l) (hG1 m).1]; rfl
  have hτz : ∀ m, evalAt (fun n => g (z' n)) (τl m) = z m := preserves_point hg hτ hτl (hW l) hl1 ha₀ ha hτa
  exact transfer_of_root (fun m => ⟨unitSeries_isIntegral T (l + 1) m, unitSeries_constantCoeff T (l + 1) m⟩) hd hvd hdv (T.π_lt l).2 (T.π_lt l).1 hG.1
    hg hτl hτ1 c1 h0 h0' (eval_mem_domain ha (hW l)) (eval_mem_domain ha₀ (hW l)) hzx hzx' hτz hθI hθ0 hθu hr0 hr1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem fin_sum_split {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : towerOfExtensions.{u} p) (hM : IsMaximallyComplete P) (T : Twist j P)
    {β β' : Fin j → series j P} (hβ' : ∀ m, IsBounded (β' m)) (hββ : ∀ m, β m = subst (T.invariantDomain p T.r) (β' m))
    (hβ : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (hFO : T.HasFiniteOrbits p β) {i : Fin j} {lam : P} (hlam : lam ≠ 0)
    {U : Fin j → PowerSeries P} (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0)
    {l : ℕ} (hl : l < T.r) {u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hG : IsAdmissible (truncatedSeries p T (l + 1) (T.r - (l + 1))) U u A) {d : Fin j → series j P}
    (hd : ∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0) (hvd : ∀ m, subst (T.v (l + 1)) (d m) = X m)
    (hdv : ∀ m, subst d (T.v (l + 1) m) = X m) :
    {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧
      R = {r | 0 < r ∧ r < 1 ∧ SplitsOn p (T.π l) (subst u (d (T.a l))) e₀ r}}.Finite := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hW : ∀ n m, IntegralityCondition (T.invariantDomain p n m) ∧ constantCoeff (T.invariantDomain p n m) = 0 :=
    fun n m => ⟨wittSeries_isIntegral hp T n m, wittSeries_constantCoeff hp T n m⟩
  set Rs : P → Set ℝ := fun e₀ => {r | 0 < r ∧ r < 1 ∧ SplitsOn p (T.π l) (subst u (d (T.a l))) e₀ r}
    with hRs
  have hx : ∀ e₀ : P, ‖e₀‖ < 1 → IsInDomain fun m => valuation e₀ (u m) :=
    fun e₀ h m => (unitRescale_isIntegral h (hG.1 m).1).2.2.2 (hG.1 m).2
  have hpt : ∀ e₀ : P, ∃ a : Fin j → P, ‖e₀‖ < 1 → IsInDomain a ∧ ∀ m, evalAt a (T.invariantDomain p (l + 1) m) = valuation e₀ (u m) :=
    fun e₀ => by
      by_cases h : ‖e₀‖ < 1
      · obtain ⟨a, ha, haz⟩ := tower_surjective hTL hM (tower_wittSeries (p := p) T (l + 1)) (hx e₀ h)
        exact ⟨a, fun _ => ⟨ha, haz⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  choose pt hpt using hpt
  set L : Set (Fin j → P) := {a | ∃ e₀ : P, ‖e₀‖ < 1 ∧ pt e₀ = a} with hL
  obtain ⟨S, hSf, hSL, hS⟩ := hFO L (fun a ⟨e₀, he, hae⟩ => hae ▸ (hpt e₀ he).1)
  have key : ∀ e₀ e₀' : P, ‖e₀‖ < 1 → ‖e₀'‖ < 1 → ∀ (g : P ≃+* P) (τ : Fin j → series j P), T.IsInvariant p β g τ →
      (∀ m, evalAt (fun l => g (pt e₀' l)) (τ m) = pt e₀ m) → Rs e₀ = Rs e₀' := by
    intro e₀ e₀' h h' g τ hK hτa
    obtain ⟨τ₂, hK₂, hinv⟩ := preserves_inv hβ hK hW
    have hτa₂ := hinv (pt e₀') (pt e₀) (hpt e₀' h').1 (hpt e₀ h).1 hτa
    ext r
    simp only [hRs, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r0, r1, hs⟩
      exact ⟨r0, r1, forward_implication hTL hM T hβ' hββ hJ hlam hU hline hl hG hd hvd hdv hK h h' (hpt e₀ h).1
        (hpt e₀' h').1 hτa (hpt e₀ h).2 (hpt e₀' h').2 r0 r1 hs⟩
    · rintro ⟨r0, r1, hs⟩
      exact ⟨r0, r1, forward_implication hTL hM T hβ' hββ hJ hlam hU hline hl hG hd hvd hdv hK₂ h' h (hpt e₀' h').1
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
  rw [h2]
  exact hτa

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
