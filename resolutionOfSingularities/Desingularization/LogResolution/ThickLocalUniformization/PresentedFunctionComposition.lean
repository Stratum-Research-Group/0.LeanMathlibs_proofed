import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.ThickLocalUniformization.CommonPresentation
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {κ κ' A A' : Type u} [Field κ] [Field κ'] [CommRing A] [CommRing A'] [Algebra κ A] [Algebra κ' A']
  {I : Ideal A} {I' : Ideal A'} {F : Type u} [NormedField F]

theorem aeval_map_apply_eq {σ : Type} (α : A →+* A') (v : σ → A) (G : MvPolynomial σ A) :
    aeval (fun i => α (v i)) (map α G) = α (aeval v G) := by
  rw [aeval_def, eval₂_map, aeval_def, eval₂_comp_left]; rfl

theorem isPresentedFunctionWithResidue_comp (e : κ →+* κ') (α : A →+* A') (hc : ∀ c, α (algebraMap κ A c) = algebraMap κ' A' (e c))
    (hI : ∀ a ∈ I, α a ∈ I') {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a) :
    IsPresentedFunctionWithResidue κ' I' (fun π' => f (π'.comp α)) (α a) := by
  classical
  obtain ⟨P, z, hz, hfz⟩ := hf
  have hv : (Sum.elim (fun j => α (P.y₀ j)) fun l => algebraMap κ' A' (e (P.φ l 0))) =
      fun i => α (Sum.elim P.y₀ (fun l => algebraMap κ A (P.φ l 0)) i) := by
    funext i; rcases i with i | l <;> simp [hc]
  let P' : ImplicitPresentation κ' I' :=
    { m := P.m, r := P.r, n := P.n, arg := P.arg, φ := fun l d => e (P.φ l d), G := fun j => map α (P.G j)
      y₀ := fun j => α (P.y₀ j)
      harg := fun l i => hI _ (P.harg l i)
      hG := fun j => by rw [hv, aeval_map_apply_eq]; exact hI _ (P.hG j)
      hJ := by
        obtain ⟨u, hu⟩ := P.hJ
        refine ⟨α u, ?_⟩
        have := hI _ hu
        rw [map_sub, map_mul, map_one, RingHom.map_det] at this
        convert this using 4
        ext j b
        simp only [hv, pderiv_map, aeval_map_apply_eq, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add,
          map_sum, map_mul, apply_ite α, map_zero, hc] }
  refine ⟨P', map α z, ?_, fun π hπ y hy => ?_⟩
  · show aeval (Sum.elim (fun j => α (P.y₀ j)) fun l => algebraMap κ' A' (e (P.φ l 0))) (map α z) - α a ∈ I'
    rw [hv, aeval_map_apply_eq, ← map_sub]; exact hI _ hz
  · have hφ : P'.seriesValue π y = P.seriesValue (π.comp α) y := by
      funext l; simp only [ImplicitPresentation.seriesValue, RingHom.comp_apply, hc]; rfl
    have hy' : P.IsSolutionAt (π.comp α) y := ⟨fun j => by
      have := hy.1 j; rw [hφ] at this; rw [← eval₂_map]; exact this, fun b => hy.2 b⟩
    show f (π.comp α) = _
    rw [hfz _ ⟨fun b => hπ.1 _, fun b hb => hπ.2 _ (hI b hb)⟩ y hy', hφ, eval₂_map]

variable [IsUltrametricDist F] [CompleteSpace F]

theorem exists_isPresentedFunctionWithResidue_comap {B : Type u} [CommRing B] [Algebra κ B] (ev : B →+* A) (hs : Function.Surjective ev)
    (hc : ∀ c, ev (algebraMap κ B c) = algebraMap κ A c) {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a) (b : B)
    (hb : ev b = a) : ∃ f' : (B →+* F) → F, IsPresentedFunctionWithResidue κ (I.comap ev) f' b ∧ ∀ π, IsAdmissible I π → f' (π.comp ev) = f π := by
  classical
  obtain ⟨P, z, hz, hfz⟩ := hf
  choose G' hG' using fun j => map_surjective ev hs (P.G j)
  choose y' hy' using fun j => hs (P.y₀ j)
  obtain ⟨z', hz'⟩ := map_surjective ev hs z
  have hv : (fun i => ev (Sum.elim y' (fun l => algebraMap κ B (P.φ l 0)) i)) =
      Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
    funext i; rcases i with i | l <;> simp [hc, hy']
  have ha : ∀ G : MvPolynomial (Fin P.m ⊕ Fin P.r) B, ev (aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) G) =
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (map ev G) := fun G => by rw [← aeval_map_apply_eq, hv]
  let P' : ImplicitPresentation κ (I.comap ev) :=
    { m := P.m, r := P.r, n := P.n, arg := P.arg, φ := P.φ, G := G', y₀ := y'
      harg := fun l i => by rw [Ideal.mem_comap, hy']; exact P.harg l i
      hG := fun j => by rw [Ideal.mem_comap, ha, hG']; exact P.hG j
      hJ := by
        obtain ⟨u, hu⟩ := P.hJ
        obtain ⟨u', rfl⟩ := hs u
        refine ⟨u', ?_⟩
        rw [Ideal.mem_comap, map_sub, map_mul, map_one, RingHom.map_det]
        convert hu using 4
        ext j c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul, ha,
          ← pderiv_map, hG', apply_ite ev, map_zero, hc] }
  let f' : (B →+* F) → F := fun ρ => if h : IsAdmissible (I.comap ev) ρ then
    eval₂ ρ (Sum.elim (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose (P'.seriesValue ρ (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose)) z' else 0
  have key : ∀ ρ, IsAdmissible (I.comap ev) ρ → ∀ y, P'.IsSolutionAt ρ y → f' ρ = eval₂ ρ (Sum.elim y (P'.seriesValue ρ y)) z' := by
    intro ρ h y hy
    simp only [f', dif_pos h]
    rw [(UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).unique (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose_spec hy]
  refine ⟨f', ⟨P', z', ?_, key⟩, fun π hπ => ?_⟩
  · show aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) z' - b ∈ I.comap ev
    rw [Ideal.mem_comap, map_sub, ha, hz', hb]; exact hz
  · obtain ⟨y, hy, -⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
    have hφ : P'.seriesValue (π.comp ev) y = P.seriesValue π y := by
      funext l; simp only [ImplicitPresentation.seriesValue, RingHom.comp_apply, hc]; rfl
    have hy2 : P'.IsSolutionAt (π.comp ev) y := ⟨fun j => by
      rw [hφ, ← eval₂_map]; show eval₂ π _ (map ev (G' j)) = 0; rw [hG']; exact hy.1 j,
      fun c => by show ‖y c - π (ev (y' c))‖ < 1; rw [hy']; exact hy.2 c⟩
    rw [key _ ⟨fun c => hπ.1 _, fun c hc' => hπ.2 _ hc'⟩ y hy2, hφ, ← eval₂_map, hz', hfz π hπ y hy]

omit [CompleteSpace F] in
theorem exists_norm_le_lt_one {N : ℕ} (z : Fin N → F) (hz : ∀ i, ‖z i‖ < 1) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖z i‖ ≤ r := by
  refine ⟨((Finset.univ.sup fun b => ‖z b‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, fun i => ?_⟩
  · have : (Finset.univ.sup fun b => ‖z b‖₊ : NNReal) < 1 := by
      rw [Finset.sup_lt_iff (by norm_num)]; intro b _; exact_mod_cast hz b
    exact_mod_cast this
  · have : ‖z i‖₊ ≤ Finset.univ.sup fun b => ‖z b‖₊ := Finset.le_sup (f := fun b => ‖z b‖₊) (Finset.mem_univ i)
    exact_mod_cast this

theorem summable_mul_prod_pow {N : ℕ} (c : (Fin N →₀ ℕ) → F) (hc : ∀ d, ‖c d‖ ≤ 1) (z : Fin N → F) (hz : ∀ i, ‖z i‖ < 1) :
    Summable fun d => c d * ∏ i, z i ^ d i := by
  obtain ⟨r, h0, h1, hr⟩ := exists_norm_le_lt_one z hz
  exact CoefficientNormBounds.summable_mul_prod_pow_of_norm_le h0 h1 c hc z hr

omit [CompleteSpace F] in
theorem norm_solution_seriesArgument_lt_one {P : ImplicitPresentation κ I} {π : A →+* F} (hπ : IsAdmissible I π) {y : Fin P.m → F} (hy : P.IsSolutionAt π y) (l i) :
    ‖y (P.arg l i)‖ < 1 := by
  have : y (P.arg l i) = (y (P.arg l i) - π (P.y₀ (P.arg l i))) + π (P.y₀ (P.arg l i)) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hy.2 _) (hπ.2 _ (P.harg l i)))

theorem apply_comp_isometry_eq (g : F →+* F) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a)
    (π : A →+* F) (hπ : IsAdmissible I π) : f (g.comp π) = g (f π) := by
  obtain ⟨P, z, -, hfz⟩ := hf
  obtain ⟨y, hy, -⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
  have hcont : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  have hφ : P.seriesValue (g.comp π) (fun j => g (y j)) = fun l => g (P.seriesValue π y l) := by
    funext l
    simp only [ImplicitPresentation.seriesValue]
    rw [(summable_mul_prod_pow _ (fun d => hπ.1 _) _ (norm_solution_seriesArgument_lt_one hπ hy l)).map_tsum g hcont]
    simp [map_prod]
  have he : ∀ G : MvPolynomial (Fin P.m ⊕ Fin P.r) A, eval₂ (g.comp π) (Sum.elim (fun j => g (y j))
      (P.seriesValue (g.comp π) fun j => g (y j))) G = g (eval₂ π (Sum.elim y (P.seriesValue π y)) G) := by
    intro G; rw [eval₂_comp_left, hφ]; congr 1; funext v; rcases v with v | v <;> rfl
  have hA : IsAdmissible I (g.comp π) := ⟨fun b => by simpa [hg] using hπ.1 b, fun b hb => by simpa [hg] using hπ.2 b hb⟩
  rw [hfz _ hA (fun j => g (y j)) ⟨fun j => by rw [he, hy.1 j, map_zero], fun b => by
    rw [RingHom.comp_apply, ← map_sub, hg]; exact hy.2 b⟩, he, hfz π hπ y hy]

def seriesTerm (χ : κ →+* F) {N : ℕ} (z : Fin N → F) (ψ : MvPowerSeries (Fin N) κ) (d : Fin N →₀ ℕ) : F := χ (ψ d) * ∏ i, z i ^ d i

theorem tsum_seriesTerm_mul (χ : κ →+* F) (hχ : ∀ c, ‖χ c‖ ≤ 1) {N : ℕ} (z : Fin N → F) (hz : ∀ i, ‖z i‖ < 1)
    (φ ψ : MvPowerSeries (Fin N) κ) : ∑' d, seriesTerm χ z (φ * ψ) d = (∑' d, seriesTerm χ z φ d) * ∑' d, seriesTerm χ z ψ d := by
  have hS : ∀ φ : MvPowerSeries (Fin N) κ, Summable (seriesTerm χ z φ) := fun φ => summable_mul_prod_pow (fun d => χ (φ d)) (fun _ => hχ _) z hz
  haveI : NonarchimedeanRing F := { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  rw [(hS φ).tsum_mul_tsum_eq_tsum_sum_antidiagonal (hS ψ) ((hS φ).mul_of_nonarchimedean (hS ψ))]
  congr 1; ext n
  have : (φ * ψ) n = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, φ q.1 * ψ q.2 := MvPowerSeries.coeff_mul n φ ψ
  simp only [seriesTerm, this, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  simp only [← hq, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]; ring

noncomputable def evalSeriesHom (χ : κ →+* F) (hχ : ∀ c, ‖χ c‖ ≤ 1) {N : ℕ} (z : Fin N → F) (hz : ∀ i, ‖z i‖ < 1) :
    MvPowerSeries (Fin N) κ →+* F where
  toFun ψ := ∑' d : Fin N →₀ ℕ, seriesTerm χ z ψ d
  map_one' := by
    classical
    have h1 : ∀ n, (1 : MvPowerSeries (Fin N) κ) n = if n = 0 then 1 else 0 := fun n => MvPowerSeries.coeff_one n
    rw [tsum_eq_single 0]
    · simp [seriesTerm, h1]
    · intro n hn; simp [seriesTerm, h1, hn]
  map_mul' φ ψ := tsum_seriesTerm_mul χ hχ z hz φ ψ
  map_zero' := by
    have : ∀ d, (0 : MvPowerSeries (Fin N) κ) d = 0 := fun _ => rfl
    simp [seriesTerm, this]
  map_add' φ ψ := by
    have hS : ∀ φ : MvPowerSeries (Fin N) κ, Summable (seriesTerm χ z φ) := fun φ => summable_mul_prod_pow (fun d => χ (φ d)) (fun _ => hχ _) z hz
    rw [← (hS φ).tsum_add (hS ψ)]; congr 1; ext n
    have : (φ + ψ) n = φ n + ψ n := rfl
    simp only [seriesTerm]; rw [this, map_add, add_mul]

theorem evalSeriesHom_apply (χ : κ →+* F) (hχ) {N : ℕ} (z : Fin N → F) (hz) (ψ : MvPowerSeries (Fin N) κ) :
    evalSeriesHom χ hχ z hz ψ = ∑' d : Fin N →₀ ℕ, χ (ψ d) * ∏ i, z i ^ d i := rfl

theorem evalSeriesHom_C (χ : κ →+* F) (hχ) {N : ℕ} (z : Fin N → F) (hz) (c) : evalSeriesHom χ hχ z hz (MvPowerSeries.C c) = χ c := by
  classical
  rw [evalSeriesHom_apply, tsum_eq_single 0]
  · have : (MvPowerSeries.C c : MvPowerSeries (Fin N) κ) 0 = c := by
      have := MvPowerSeries.coeff_C (R := κ) (0 : Fin N →₀ ℕ) c; rw [if_pos rfl] at this; exact this
    simp [this]
  · intro n hn
    have : (MvPowerSeries.C c : MvPowerSeries (Fin N) κ) n = 0 := by
      have := MvPowerSeries.coeff_C (R := κ) n c; rw [if_neg hn] at this; exact this
    simp [this]

theorem evalSeriesHom_X (χ : κ →+* F) (hχ) {N : ℕ} (z : Fin N → F) (hz) (i) : evalSeriesHom χ hχ z hz (MvPowerSeries.X i) = z i := by
  classical
  have hX : ∀ n, (MvPowerSeries.X i : MvPowerSeries (Fin N) κ) n = if n = Finsupp.single i 1 then 1 else 0 :=
    fun n => MvPowerSeries.coeff_X n i
  rw [evalSeriesHom_apply, tsum_eq_single (Finsupp.single i 1)]
  · rw [hX, if_pos rfl, map_one, one_mul, Finset.prod_eq_single i] <;> simp +contextual [Finsupp.single_apply, eq_comm]
  · intro n hn; simp [hX, hn]

theorem apply_eq_tsum_taylorMap_of_isTwist {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e) (π : κ →+* F) (hπ : ∀ c, ‖π c‖ ≤ 1)
    (σ : Fin e → F) (hσ : ∀ b, ‖σ b‖ < 1) (χ : κ →+* F) (hχ : IsTwist t π σ χ) (c : κ) :
    χ c = ∑' d : Fin e →₀ ℕ, π (t.T c d) * ∏ i, σ i ^ d i := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_norm_le_lt_one σ hσ
  obtain ⟨χ0, -, hu⟩ := twistExistsUnique t F π σ hπ hσ
  have hc : IsTwist t π σ (TaylorHom.taylorHom t π σ hπ r hr0 hr1 hr) :=
    ⟨fun b => TaylorHom.taylorHom_pBasis t _ σ hπ r hr0 hr1 hr b, r, hr1, TaylorHom.norm_taylorHom_sub_le t _ σ hπ r hr0 hr1 hr⟩
  rw [hu χ hχ, ← hu _ hc, TaylorHom.taylorHom_apply]
  rfl

end Desingularization.LogResolution.ThickLocalUniformization.henselValues
