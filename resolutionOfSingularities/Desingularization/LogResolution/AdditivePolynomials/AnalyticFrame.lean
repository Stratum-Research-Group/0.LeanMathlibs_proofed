import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.SupNormLinearCombination
import Desingularization.LogResolution.AdditivePolynomials.ResidueFieldCardinality
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

theorem hasAnalyticFramesOfBaseChange_of_isometriesTransitive {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : HasAnalyticFramesOfBaseChange k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hsF heF hkap E S' hBC
  obtain ⟨hT1, hT2, hT3⟩ := taylorProperties (k := k) (p := p) QuotientKind.top K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  intro r h
  have hM : S'.M = Y.S.M := hBC.1
  let hS : Fin r → Y.S.M := fun l => ⟨(h l : K), hM ▸ (h l).2⟩
  have hΦ' : ∀ l, S'.Φ (h l) = map (E.i : P →+* E.Q) (Y.S.Φ (hS l)) := fun l => hBC.2 (hS l) (h l) rfl
  let yK : Fin r → Y.KKj := fun l => ⟨η (hS l), hT2 (hS l)⟩
  have hΦt : ∀ l, Y.S.Φ (hS l) = Y.tayj (yK l) := fun l => (hT1 (hS l) (yK l) rfl).symm
  have honto : ∀ x : ℝ, 0 ≤ x → ∃ c : Y.Kj, ‖c‖ = x := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := Y.T.P₀_onto x hx
    exact ⟨⟨c, by rw [Y.Kj_eq]; exact le_sup_left (a := Y.T.K') (Y.T.le₁ hc)⟩, hcx⟩
  obtain ⟨d, σ, frameCoeffMatrix, B0, horth, hnorm, hrec⟩ :=
    exists_orthonormal_frame (F := Y.Kj) (V := P) (fun a => rfl) Y.Kj_sph honto (fun l => η (hS l))
  simp only [Algebra.smul_def] at horth hnorm hrec
  let incl : Y.Kj →+* Y.KKj := Subfield.inclusion Y.Kj_le
  let Af : Matrix (Fin d) (Fin r) Y.Kj := fun a l => ∑ l', if σ l' = l then frameCoeffMatrix a l' else 0
  have hAf : ∀ a l, ((Af a l : Y.Kj) : P) = ∑ l', if σ l' = l then (frameCoeffMatrix a l' : P) else 0 := by
    intro a l
    simp only [Af, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    split_ifs <;> rfl
  let ser : Y.Kj → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun x => map (E.i : P →+* E.Q) (fiberCoeff hj (Y.tayj (incl x)) 0)
  have hup : ∀ x, baseToAll hj (ser x) = map (E.i : P →+* E.Q) (Y.tayj (incl x)) :=
    fun x => baseToAll_map_fiberCoeff hj _ (hT3 _ x.2)
  have hser_le : ∀ x J, ‖coeff J (ser x)‖ ≤ ‖x‖ := fun x J => by
    rw [coeff_map]; exact (E.iso _).trans_le (Y.tayj_le _ _)
  refine ⟨d, fun a l => ser (Af a l), fun l a => ser (B0 l a), fun a l => ⟨⟨_, hser_le _⟩, ⟨_, hser_le _⟩⟩,
    ?_, ?_⟩
  · intro l
    have key : yK l = ∑ a, incl (B0 l a) * ∑ l', incl (Af a l') * yK l' := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul]
      show η (hS l) = ∑ a, (B0 l a : P) * ∑ l', (Af a l' : P) * η (hS l')
      rw [hrec l]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      simp only [hAf]
      have := sum_smul_eq_sum_smul_sum_comp (R := P) (V := P) σ (fun a l' => (frameCoeffMatrix a l' : P)) (fun b => if b = a then 1 else 0)
        (fun l' => η (hS l'))
      simp only [smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at this
      rw [this]; rfl
    simp only [hup, hΦ']
    rw [hΦt l, key]
    simp only [map_sum, map_mul, hΦt]
  · intro a₀ ha₀ c ρ hρ
    obtain ⟨g, giso, gval⟩ := exists_isometry_evalTsum_taylorCompleted hSmallEmbeddingExtends Y E a₀ ha₀
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    have hsep : IsSeparatingBasis k t := by
      show IsPBasis t
      unfold IsPBasis
      rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.ringExpChar_eq_of_charP_prime p K]
      exact hF.sep
    have hHomB : IsometriesTransitiveOnBlocks S' hj := (hFiberNormHomogeneity K E.Q v G (E.i.comp η) hF.vff hF.thick
      (fun x => by rw [AlgHom.comp_apply, E.iso, hv])
      (Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal.cardLtResidueField_range_comp_of_isometry η E.i E.iso (Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal.cardLtResidueField_range Y)) n t j hj S' E.big hsep).1
    have hg_pt : ∀ hh : S'.M, g ((E.i.comp η) hh) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero a₀) (S'.Φ hh) := by
      intro hh
      let hh' : Y.S.M := ⟨(hh : K), hM ▸ hh.2⟩
      have h1 := gval ⟨η hh', hT2 hh'⟩
      rw [hT1 hh' _ rfl] at h1
      rw [hBC.2 hh' hh rfl]; exact h1
    obtain ⟨τ, -, hτ0, -, hτblk⟩ := hHomB g (extendByZero a₀) giso (norm_extendByZero_lt_one ha₀) hg_pt
    let μ : Fin d → E.Q := fun a => g.symm (c a)
    let c' : Fin r → E.Q := fun l => ∑ a, μ a * E.i (Af a l : P)
    have hkey := hτblk 0 (fun m => by simp) r c' h
    have h1 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g ((0 : Fin j → E.Q) i)) (τ m)) = a₀ := by
      funext m
      simp only [Pi.zero_apply, map_zero]
      rw [show (fun _ : Fin j => (0 : E.Q)) = 0 from rfl, evalTsum_zero, hτ0, extendByZero_castLE]
    have h2 : (fun s => g (c' s)) = fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (ser (Af a l)) := by
      funext l
      simp only [c', μ, map_sum, map_mul, AlgEquiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have h3 := gval (incl (Af a l))
      rw [evalTsum_extendByZero_of_varsSubset hj ?_ a₀] at h3
      · exact h3
      · intro I hI m hm
        rw [coeff_map] at hI
        exact hT3 _ (Af a l).2 I (fun h0 => hI (by rw [h0, map_zero])) m hm
    rw [h1, h2] at hkey
    rw [hkey]
    let Z : Fin d → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
      fun a => ∑ l', (frameCoeffMatrix a l' : P) • restrictToFiber (j := j) (Y.S.Φ (hS (σ l')))
    have hblk : blockNorm S' hj 0 c' h = Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, μ a • map (E.i : P →+* E.Q) (Z a)) := by
      unfold blockNorm
      congr 1
      simp only [fiberAt_zero, hΦ', restrictToFiber_map, Z, map_sum, map_smul_eq_smul_map]
      simp only [c', hAf, map_sum, apply_ite, map_zero]
      exact sum_smul_eq_sum_smul_sum_comp σ (fun a l' => E.i (frameCoeffMatrix a l' : P)) μ _
    rw [hblk]
    have hZ : ∀ a I, ‖coeff I (Z a)‖ ≤ 1 := fun a I =>
      (norm_coeff_sum_smul_restrictToFiber_le Y hT1 hT2 hT3 (fun l' => hS (σ l')) (frameCoeffMatrix a) I).trans (hnorm a).le
    have hlow : ∀ (y : Fin d → P) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • Z b) :=
      norm_le_supNorm_sum_smul_restrictToFiber Y (fun l' => hS (σ l')) frameCoeffMatrix horth
    rw [supNorm_sum_smul_map_le_iff (E.i : P →+* E.Q) E.iso Y.T.big.sph Z hZ hlow μ ρ hρ]
    refine forall_congr' fun a => ?_
    have : ‖μ a‖ = ‖c a‖ := by
      rw [← giso (μ a)]; simp [μ]
    rw [this]

end Desingularization.LogResolution.AnalyticFrames
