import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrameReindexing
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FiberCoefficients

theorem exists_adapted_frame {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBlockHom : blockHom k p) (hDenseOrbitProperty : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) : ExistsAnalyticFrame k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hsj Y E S' hBC
  obtain ⟨hT1, hT2, hT3⟩ := expansion_exists (k := k) (p := p) ExtensionKind.top K P v η n t s j hj hv hF hsj Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  intro r h
  have hM : S'.M = Y.S.M := hBC.1
  let hS : Fin r → Y.S.M := fun l => ⟨(h l : K), hM ▸ (h l).2⟩
  have hΦ' : ∀ l, S'.Φ (h l) = map (E.i : P →+* E.Q) (Y.S.Φ (hS l)) :=
    fun l => hBC.2 (hS l) (h l) rfl
  let yK : Fin r → Y.KKj := fun l => ⟨η (hS l), hT2 (hS l)⟩
  have hΦt : ∀ l, Y.S.Φ (hS l) = Y.tayj (yK l) := fun l => (hT1 (hS l) (yK l) rfl).symm
  have honto : ∀ x : ℝ, 0 ≤ x → ∃ c : Y.Kj, ‖c‖ = x := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := Y.T.P₀_onto x hx
    exact ⟨⟨c, by rw [Y.Kj_eq]; exact le_sup_left (a := Y.T.K') (Y.T.le₁ hc)⟩, hcx⟩
  obtain ⟨d, σ, frameMatrix, B0, horth, hnorm, hrec⟩ :=
    exists_frame (F := Y.Kj) (V := P) (fun a => rfl) Y.Kj_sph honto (fun l => η (hS l))
  simp only [Algebra.smul_def] at horth hnorm hrec
  let incl : Y.Kj →+* Y.KKj := Subfield.inclusion Y.Kj_le
  let Af : Matrix (Fin d) (Fin r) Y.Kj := fun a l => ∑ l', if σ l' = l then frameMatrix a l' else 0
  have hAf : ∀ a l, ((Af a l : Y.Kj) : P) = ∑ l', if σ l' = l then (frameMatrix a l' : P) else 0 := by
    intro a l
    simp only [Af, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    split_ifs <;> rfl
  let ser : Y.Kj → series j E.Q := fun x => map (E.i : P →+* E.Q) (coordinateValuation hj (Y.tayj (incl x)) 0)
  have hup : ∀ x, chartLift hj (ser x) = map (E.i : P →+* E.Q) (Y.tayj (incl x)) :=
    fun x => map_extendVariables_comm hj _ (hT3 _ x.2)
  have hser_le : ∀ x J, ‖coeff J (ser x)‖ ≤ ‖x‖ := fun x J => by
    rw [coeff_map]; exact (E.iso _).trans_le (Y.tayj_le _ _)
  refine ⟨d, fun a l => ser (Af a l), fun l a => ser (B0 l a),
    fun a l => ⟨⟨_, hser_le _⟩, ⟨_, hser_le _⟩⟩, ?_, ?_⟩
  · intro l
    have key : yK l = ∑ a, incl (B0 l a) * ∑ l', incl (Af a l') * yK l' := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul]
      show η (hS l) = ∑ a, (B0 l a : P) * ∑ l', (Af a l' : P) * η (hS l')
      rw [hrec l]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      simp only [hAf]
      have := linearCombination_reindex (R := P) (V := P) σ (fun a l' => (frameMatrix a l' : P))
        (fun b => if b = a then 1 else 0) (fun l' => η (hS l'))
      simp only [smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at this
      rw [this]; rfl
    simp only [hup, hΦ']
    rw [hΦt l, key]
    simp only [map_sum, map_mul, hΦt]
  · intro a₀ ha₀ c ρ hρ
    obtain ⟨g, giso, gval⟩ := exists_transport hDenseOrbitProperty Y E a₀ ha₀
    have hHomB : ballHom S' hj := (hBlockHom K E.Q v (E.i.comp η) hF.vff hF.thick
      (fun x => by rw [AlgHom.comp_apply, E.iso, hv]) n t j hj S' E.big hF.sep).1
    have hg_pt : ∀ hh : S'.M, g ((E.i.comp η) hh) = evalAt (extensionMap a₀) (S'.Φ hh) := by
      intro hh
      let hh' : Y.S.M := ⟨(hh : K), hM ▸ hh.2⟩
      have h1 := gval ⟨η hh', hT2 hh'⟩
      rw [hT1 hh' _ rfl] at h1
      rw [hBC.2 hh' hh rfl]; exact h1
    obtain ⟨τ, -, hτ0, -, hτblk⟩ := hHomB g (extensionMap a₀) giso (norm_extendByZero_lt ha₀) hg_pt
    let μ : Fin d → E.Q := fun a => g.symm (c a)
    let c' : Fin r → E.Q := fun l => ∑ a, μ a * E.i (Af a l : P)
    have hkey := hτblk 0 (fun m => by simp) r c' h
    have h1 : (fun m => evalAt (fun i => g ((0 : Fin j → E.Q) i)) (τ m)) = a₀ := by
      funext m
      simp only [Pi.zero_apply, map_zero]
      rw [show (fun _ : Fin j => (0 : E.Q)) = 0 from rfl, eval_zero_point, hτ0, extendByZero_castLE]
    have h2 : (fun s => g (c' s)) = fun l => ∑ a, c a * evalAt a₀ (ser (Af a l)) := by
      funext l
      simp only [c', μ, map_sum, map_mul, AlgEquiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have h3 := gval (incl (Af a l))
      rw [eval_of_mem_supported hj ?_ a₀] at h3
      · exact h3
      · intro I hI m hm
        rw [coeff_map] at hI
        exact hT3 _ (Af a l).2 I (fun h0 => hI (by rw [h0, map_zero])) m hm
    rw [h1, h2] at hkey
    rw [hkey]
    let Z : Fin d → MvPowerSeries (valuationVector n j) P :=
      fun a => ∑ l', (frameMatrix a l' : P) • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (hS (σ l')))
    have hblk : blockBound S' hj 0 c' h = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a, μ a • map (E.i : P →+* E.Q) (Z a)) := by
      unfold blockBound
      congr 1
      simp only [fiber_zero, hΦ', fiber_map, Z, map_sum, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FiberCoefficients.map_smul]
      simp only [c', hAf, map_sum, apply_ite, map_zero]
      exact linearCombination_reindex σ (fun a l' => E.i (frameMatrix a l' : P)) μ _
    rw [hblk]
    have hZ : ∀ a I, ‖coeff I (Z a)‖ ≤ 1 := fun a I =>
      (coeff_fiber_linearCombination_le Y hT1 hT2 hT3 (fun l' => hS (σ l')) (frameMatrix a) I).trans (hnorm a).le
    have hlow : ∀ (y : Fin d → P) a, ‖y a‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, y b • Z b) :=
      frame_apply_zero Y (fun l' => hS (σ l')) frameMatrix horth
    rw [level_zero (E.i : P →+* E.Q) E.iso Y.T.big.sph Z hZ hlow μ ρ hρ]
    refine forall_congr' fun a => ?_
    have : ‖μ a‖ = ‖c a‖ := by
      rw [← giso (μ a)]; simp [μ]
    rw [this]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
