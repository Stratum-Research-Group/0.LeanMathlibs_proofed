import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftingCondition
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : residue U.K' →+* E}

theorem action_apply (G : CurveActionData U) (F : CoordinateFrame U.I G.Cb) (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (residue U.K')))
    (a₀ l₀ : Fin F.m) (H : DomainHypotheses U.K' U.x U.I G.C G.Cb F γ)
    (hred : HasGoodReduction U red) (φ₁ : residue U.K' →+* E)
    (hφ₁ : ∀ a : valuationField U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylorExpansion (a : U.K'))) (hL : IsValidLastCoordinate U red φ₁)
    (ub : Fin j → residue U.K') (hub₁ : IsPullback p fun i => φ₁ (ub i)) (hub₂ : IsPullback p fun i => φ₂ (ub i))
    (hCanonE : ∀ (T₁ T₂ : residue U.K' →+* E) (A : Matrix (Fin F.m) (Fin F.m) E),
      (IsPullback p fun i => T₁ (ub i)) → (IsPullback p fun i => T₂ (ub i)) → IsTriangular A → (∀ a, A a a ≠ 0) →
      (∀ G ∈ extension T₂ F.ideal, substitution A G ∈ extension T₁ F.ideal) → ∀ i : ℕ,
      γ.map (fun f => T₂ (f.coeff i)) * A = (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i)))
    (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ residue U.K')
    (hRepE : ∀ (φ₁ φ₂ : residue U.K' →+* E) (g : Matrix (Fin U.M) (Fin U.M) E), IsTriangular g →
      (∀ G ∈ U.I, substitution g (map φ₂ G) ∈ U.I.map (map φ₁)) →
      (∀ i, substitution g (map φ₂ (F.y i)) ∈ Submodule.span E (map φ₁ '' (G.Cb : Set _))) →
      let Θ : Matrix (Fin F.m) (Fin F.m) E := Matrix.of fun i i' => pairing φ₁ (l i') (substitution g (map φ₂ (F.y i)))
      IsTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
      (∀ i, substitution g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁)) ∧
      ∀ Q ∈ extension φ₂ F.ideal, substitution Θ Q ∈ extension φ₁ F.ideal)
    (Dh : LiftingData U E red φ₂) (htriΘ : ∀ a l, a < l → Dh.Θ a l = 0)
    (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖) (hU1 : LiftingCondition U h Dh.H) (hstab : U.stabilizer G.C Dh.H)
    (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1) (hΘd : ∀ a, ((Dh.Θ a a : U.O) : series j P) = MvPowerSeries.C (w a))
    (yt : Fin F.m → G.C) (hyt : ∀ i, representationRing U.K' U.x U.I (yt i : P) (F.y i))
    (Yx : Fin F.m → MvPolynomial (Fin U.M) (valuationField U.K')) (hYx : ∀ i, reduceIntegral U.K' (Yx i) = F.y i)
    (x : G.C →+* P) (hxle : ∀ z : G.C, ‖x z‖ ≤ ‖(z : P)‖) {t : P} (ht : ‖t‖ ≤ 1) (hxt : residueAt H.domain t x)
    (xt xt' : U.AA →+* P) (hxt_ext : ∀ z : G.C, xt ⟨z, G.le z.2⟩ = x z)
    (hxt'le : ∀ z : U.AA, ‖xt' z‖ ≤ ‖(z : P)‖)
    (hU2 : ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c i : series j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (xt y) - ∑ i, MvPowerSeries.constantCoeff (c i : series j P) * xt' (m i)‖ < 1) :
    ∀ i, restrictScalars (xt' ⟨yt i, G.le (yt i).2⟩) = ∑ i', (γ i i').eval₂ (smallRadius U.K')
      ((restrictScalars (∏ a, w a ^ F.α l₀ a) / restrictScalars (∏ a, w a ^ F.α a₀ a)) * heightBound h hiso (restrictScalars t)) * restrictScalars (yt i' : P) := by
  have hI : descendedIdeal U.K' U.x U.I := H.hI
  have hCbI : ∀ Gb ∈ U.I, Gb ∈ G.Cb := fun Gb hGb => by
    obtain ⟨G', hR, hlt⟩ := (hI.2 Gb).1 hGb
    exact (G.Cb_eq Gb).2 ⟨G', hR, 0, G.C.zero_mem, by rwa [sub_zero]⟩
  have hCbL : ∀ Gb ∈ G.Cb, ∃ Y : MvPolynomial (Fin U.M) (valuationField U.K'), reduceIntegral U.K' Y = Gb ∧ ∃ y ∈ G.C,
      ‖evalIntegral U.K' U.x Y - y‖ < 1 := fun Gb hGb => by
    obtain ⟨G', hR, y, hy, hlt⟩ := (G.Cb_eq Gb).1 hGb
    obtain ⟨Y, rfl, hY⟩ := mem_integers_of_reduction U.K' hR
    exact ⟨Y, hY, y, hy, by rwa [evalMod_eq_iff]⟩
  have hg : IsTriangular Dh.generator := fun a l hal => by
    simp only [LiftingData.generator, Matrix.of_apply, htriΘ a l hal, ZeroMemClass.coe_zero]; exact reduction_zero hred
  have hyp1 := Dh.exists_representation hred φ₁ hL hI
  have hyp2 := fun i => Dh.representation_eq hred φ₁ hL hφ₁ G.le hCbI hCbL H.cl hstab hI (F.y i) (F.mem i)
  obtain ⟨hT', hD', h3, hext⟩ := hRepE φ₁ φ₂ Dh.generator hg hyp1 hyp2
  set Θ' : Matrix (Fin F.m) (Fin F.m) E :=
    Matrix.of fun i i' => pairing φ₁ (l i') (substitution Dh.generator (map φ₂ (F.y i))) with hΘ'
  set θt := transitionSeries Dh F l Yx with hθt
  have hredθ : ∀ i i', reduceIntegralSubring hred (θt i i') = Θ' i i' := fun i i' =>
    integralReduction_theta Dh hred φ₁ hL hφ₁ F l Yx hYx i i'
  set Ω : Matrix (Fin F.m) (Fin F.m) (residue P) := Matrix.of fun i i' => differential U (θt i i') with hΩ
  have hΩd : ∀ i, Ω i i = restrictScalars (∏ a, w a ^ F.α i a) ∧ restrictScalars (∏ a, w a ^ F.α i a) ≠ 0 := fun i =>
    differential_diagonal Dh hred w hw hΘd (F.α i) (θt i i) (by rw [hredθ]; exact hD' i)
  have hΩtri : ∀ i i', i < i' → Ω i i' = 0 := fun i i' hii => by
    have : reduceIntegralSubring hred (θt i i') = reduceIntegralSubring hred 0 := by rw [hredθ, map_zero]; exact hT' i i' hii
    simp only [hΩ, Matrix.of_apply]; rw [differential_eq hred this, map_zero]
  have hΩne : ∀ i, Ω i i ≠ 0 := fun i => by rw [(hΩd i).1]; exact (hΩd i).2
  have hΘ'd : ∀ i, Θ' i i ≠ 0 := fun i h0 => by
    have : reduceIntegralSubring hred (θt i i) = reduceIntegralSubring hred 0 := by rw [hredθ, map_zero]; exact h0
    apply hΩne i; simp only [hΩ, Matrix.of_apply]; rw [differential_eq hred this, map_zero]
  have hcan := hCanonE φ₁ φ₂ Θ' hub₁ hub₂ hT' hΘ'd hext
  have hentry : ∀ n i i', ∑ l, reduceIntegralSubring hred (Dh.cc (liftReduction ((γ i l).coeff n))) * reduceIntegralSubring hred (θt l i') =
      (reduceIntegralSubring hred (θt l₀ l₀) / reduceIntegralSubring hred (θt a₀ a₀)) ^ n *
        ∑ l, reduceIntegralSubring hred (θt i l) * reduceIntegralSubring hred (taylorExpansionIntegral U (liftReduction ((γ l i').coeff n))) := by
    intro n i i'
    have := congrFun (congrFun (hcan n) i) i'
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [hredθ, integralReduction_apply, Dh.hcc_red, taylorExpansion_coe, ← hφ₁, ringLift_spec]
    exact this
  have hvne : reduceIntegralSubring hred (θt a₀ a₀) ≠ 0 := by rw [hredθ]; exact hΘ'd a₀
  have hωne : differential U (θt a₀ a₀) ≠ 0 := hΩne a₀
  have htr := fun n => transfer (reduceIntegralSubring hred) (differential U) (fun a b hab => differential_eq hred hab)
    (fun i l => Dh.cc (liftReduction ((γ i l).coeff n))) θt θt (fun i l => taylorExpansionIntegral U (liftReduction ((γ i l).coeff n)))
    (θt l₀ l₀) (θt a₀ a₀) hvne hωne n (hentry n)
  have hcc' : ∀ q, differential U (Dh.cc (liftReduction q)) = (heightBound h hiso).comp (smallRadius U.K') q := fun q => by
    rw [differential_const Dh h hiso hU1, RingHom.comp_apply, ← residue_epsilon, ringLift_spec]
  have htay' : ∀ q, differential U (taylorExpansionIntegral U (liftReduction q)) = smallRadius U.K' q := fun q => by
    rw [differential_taylorExpansion, ← residue_epsilon, ringLift_spec]
  have hcanon : ∀ n i i', ∑ l, (heightBound h hiso).comp (smallRadius U.K') ((γ i l).coeff n) * Ω l i' =
      (Ω l₀ l₀ / Ω a₀ a₀) ^ n * ∑ l, Ω i l * smallRadius U.K' ((γ l i').coeff n) := fun n i i' => by
    have := htr n i i'
    simp only [hcc', htay'] at this
    exact this
  let ytA : Fin F.m → U.AA := fun i => ⟨yt i, G.le (yt i).2⟩
  have hst : ∀ i, ‖Dh.H (U.jA (ytA i)) - ∑ i', U.jO (θt i i') * U.jA (ytA i')‖ < 1 := fun i =>
    basic_identity Dh hred φ₁ hL hφ₁ F l Yx hI hYx Θ' (fun _ _ => rfl) h3 ytA hyt i
  have hb_r : ∀ l, heightBound h hiso (restrictScalars (yt l : P)) = ∑ i', Ω l i' * restrictScalars (yt i' : P) := fun l =>
    residue_sum_eq Dh h hiso hU1 (ytA l) (hyt l).1 (θt l) ytA (fun i => (hyt i).1) (hst l)
  have hX : ∀ i, ∑ i', Ω i i' * restrictScalars (xt' (ytA i')) =
      ∑ l, (γ i l).eval₂ ((heightBound h hiso).comp (smallRadius U.K')) (heightBound h hiso (restrictScalars t)) * ∑ i', Ω l i' * restrictScalars (yt i' : P) := by
    intro i
    have h1 := hU2 (ytA i) F.m (fun i' => θt i i') ytA (fun i' => ⟨(θt i i').2, (hyt i').1⟩) (hst i)
    have hm : ∀ i', ‖xt' (ytA i')‖ ≤ 1 := fun i' => (hxt'le _).trans (hyt i').1
    have hxi : ‖xt (ytA i)‖ ≤ 1 := by rw [hxt_ext]; exact (hxle _).trans (hyt i).1
    have h2 : restrictScalars (h (xt (ytA i))) = ∑ i', differential U (θt i i') * restrictScalars (xt' (ytA i')) := by
      rw [← residue_sum_const (fun i' => θt i i') (fun i' => xt' (ytA i')) hm]
      exact residue_congr (by rw [hiso]; exact hxi)
        (norm_sum_le_one _ _ fun i' _ => norm_mul_le_one (const_le U _) (hm i')) h1
    have h4 : restrictScalars (h (xt (ytA i))) = heightBound h hiso (restrictScalars (x (yt i))) := by
      rw [residue_le_bound h hiso (by rw [← hxt_ext]; exact hxi), hxt_ext]
    rw [H.residueAt_generator yt hyt x hxle ht hxt i, map_sum] at h4
    simp only [map_mul, Polynomial.hom_eval₂, hb_r] at h4
    rw [← h4]
    exact h2.symm
  have key := generates_of_hypotheses Ω hΩtri hΩne γ (smallRadius U.K') ((heightBound h hiso).comp (smallRadius U.K')) (Ω l₀ l₀ / Ω a₀ a₀)
    (heightBound h hiso (restrictScalars t)) hcanon (fun i => restrictScalars (yt i : P)) (fun i => restrictScalars (xt' (ytA i))) hX
  intro i
  rw [key i, ← (hΩd l₀).1, ← (hΩd a₀).1]
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
