import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.StableFrameWithinOne
import Desingularization.LogResolution.FFiniteResolution.GroundChange.WoundCompleteTargetsWindow
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalityUnderIsometry
open scoped Topology
open MvPolynomial Filter
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.AdditivePolynomials.PivotBasis Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section
variable (p : ℕ)

def ExistsAmbientFrame : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (T : E →+* Kb)
    (K'' Kc : Subfield Kb) (j e e' : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (b : Fin e' → Kb) (alc : κ →+* Kb)
    (ze : Fin F.e'' → Fin F.m → E) (θ : Kb) (g : Polynomial Kb),
    F.ReducedIdealEqWithUnit → WoundFrames.IsWound F.Ibar →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T' : E →+* H),
      (∀ y, ‖T' y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T') →
    EmbeddingPairsAgreeOnRelationCoeffs p F →
    (∀ b l, ‖ze b l‖ ≤ F.ρ) →
    (∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin F.m → E)) (fun r => F.a r) (F.ssIdx b) -
        F.al (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → E) = Matrix.vecMul (ze b) F.M) →
    (∀ x, ‖T x‖ = ‖x‖) → Desingularization.AbsorbingWords.SphericallyComplete K'' → (∀ x ∈ F.P, T x ∈ K'') →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'' → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u'' a : Kb)) s) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (F.u a)) b) →
    (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) →
    (∀ i, T (F.a (F.tIdx i) ⟨0, F.m_pos⟩) ∈ Kc) →
    (∀ c, alc c ∈ Kc ∧ ‖alc c‖ ≤ 1) → (∀ i, alc (F.s0 i) = T (F.al (F.s0 i))) →
    (∃ r : ℝ, r < 1 ∧ ∀ c, ‖alc c - T (F.al c)‖ ≤ r) →
    g.Monic → (∀ i, g.coeff i ∈ K'' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1) →
    g.eval θ = 0 → ‖(Polynomial.derivative g).eval θ‖ = 1 →
    IsClosed ((Kc ⊔ Subfield.closure {θ} : Subfield Kb) : Set Kb) →
    (∀ x ∈ Kc ⊔ Subfield.closure {θ}, IsSeparable Kc x) →
    (∀ r l, T (F.a r l) ∈ Kc ⊔ Subfield.closure {θ}) →
    (∀ ρ : ℝ, 1 < ρ → ∃ M', WoundFrames.IsLowerTriangularOver (Kc ⊔ Subfield.closure {θ}) (fun a => T (F.M a a)) M' ∧
      WoundFrames.IsFrameDistLE M' (F.M.map T) ρ) →
    ∀ (M1 : Type u) [NormedField M1] [IsUltrametricDist M1] [CompleteSpace M1] [CharP M1 p]
      (f : (Kc ⊔ Subfield.closure {θ} : Subfield Kb) →+* M1) (Bm : Matrix (Fin F.m) (Fin F.m) M1),
      (∀ x, ‖f x‖ = ‖x‖) → Desingularization.AbsorbingWords.SphericallyComplete M1 → (∀ x : M1, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖) →
      (∀ a l, a < l → Bm a l = 0) → (∀ a (x : (Kc ⊔ Subfield.closure {θ} : Subfield Kb)), (x : Kb) = T (F.M a a) → Bm a a = f x) →
      (∀ r : ℝ, 1 < r → ∃ N : Matrix (Fin F.m) (Fin F.m) (Kc ⊔ Subfield.closure {θ} : Subfield Kb),
        (∀ a l, a < l → N a l = 0) ∧ (∀ a, (N a a : Kb) = T (F.M a a)) ∧ WoundFrames.IsFrameDistLE (N.map f) Bm r ∧
        WoundFrames.IsFrameDistLE (N.map (Kc ⊔ Subfield.closure {θ}).subtype) (F.M.map T) r) →
      ∃ (F' : FrobeniusFiniteFrame p M1 κ) (hm : F'.m = F.m), (∀ a l, F'.M a l = Bm (Fin.cast hm a) (Fin.cast hm l)) ∧
        (∀ r l, F'.a r l ∈ f.fieldRange) ∧ (∀ c, F'.al c ∈ f.fieldRange) ∧ (∀ a, F'.M a a ∈ f.fieldRange) ∧
        F'.ReducedIdealEqWithUnit ∧ WoundFrames.IsWound F'.Ibar

end

namespace WoundStabilization
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.PivotBasisDehomogenization

private theorem sphericallyComplete_top {E : Type u} [NormedField E] (h : Desingularization.AbsorbingWords.SphericallyComplete E) :
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) := by
  intro S hS hP
  obtain ⟨c, hc⟩ := h ((fun a : (⊤ : Subfield E) × ℝ => ((a.1 : E), a.2)) '' S) (hS.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := hP a ha b hb
    exact ⟨(w : E), by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw1,
      by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw2⟩)
  refine ⟨⟨c, Subfield.mem_top c⟩, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  intro a ha
  have := hc ((a.1 : E), a.2) ⟨a, ha, rfl⟩
  simpa [Metric.mem_closedBall, Subtype.dist_eq] using this

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

private theorem linearSubst_mem_span_of_norm_le_one (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) (h : F.ReducedIdealEqWithUnit)
    (hON : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T)
    {d : ℕ} (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β : Fin d → Fin F.m →₀ ℕ)
    (hsp : ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s)
    (G0' : Fin d → MvPolynomial (Fin F.m) E)
    (hpiv : ∀ s s', MvPolynomial.coeff (β s') (G0' s) = if s = s' then 1 else 0)
    (hdeg : ∀ s, (G0' s).totalDegree ≤ F.dg)
    {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1)
    (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : Fin d → MvPowerSeries (Fin F.m) E)
    (hq : ∀ s i, IsRestrictedRadius R (q s i)) (hq0 : ∀ s, IsRestrictedRadius R (q0 s)) {β₀ c : ℝ} (hc0 : 0 ≤ c)
    (hκ1 : max (Real.exp (-β₀)) c < 1)
    (ht2 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤
      max (Real.exp (-β₀)) c)
    (htB : ∀ r, 1 ≤ r → r ≤ R → ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      r ^ I.degree ≤ max (Real.exp (-β₀)) (c * r ^ F.dg))
    (hc : ScaledUltralimitData H t U K Rg π) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (ha : ∀ n r l, T₁ n (F.a r l) = T₂ n (F.a r l)) (hL : ∀ n, F.AreLinkedOnGround (T₁ n) (T₂ n))
    (τR : Matrix (Fin F.m) (Fin F.m) Rg)
    (hτ : ∀ n, τR.map (evalRingHom Rg n) = F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹)
    (hτb : ∀ n a l, ‖(F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) a l‖ ≤ 1)
    (Gt : Fin d → MvPolynomial (Fin F.m) (normValuationSubring E)) (hGt : ∀ s, MvPolynomial.map (normValuationSubring E).subtype (Gt s) = G0' s)
    (hGtr : ∀ s, MvPolynomial.map (IsLocalRing.residue (normValuationSubring E)) (Gt s) = Gb s) (s : Fin d) :
    linearSubst (τR.map π) (MvPolynomial.map (residueFieldHom hc T₁ hT₁) (Gb s)) ∈
      Submodule.span K (Set.range fun s' => MvPolynomial.map (residueFieldHom hc T₂ hT₂) (Gb s')) := by
  classical
  set κ₀ := max (Real.exp (-β₀)) c with hκ₀d
  have hκ₀ : 0 ≤ κ₀ := le_max_of_le_right hc0
  set L₁ := MvPolynomial.map (valuationSubringHom hc T₁ hT₁) (Gt s) with hL₁
  set γR : Fin d → Rg := fun s' => MvPolynomial.coeff (β s') (linearSubst τR L₁) with hγR
  set Rem := linearSubst τR L₁ - ∑ s', γR s' • MvPolynomial.map (valuationSubringHom hc T₂ hT₂) (Gt s') with hRem
  have e1 : ∀ n, MvPolynomial.map (evalRingHom Rg n) (linearSubst τR L₁) =
      linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) (MvPolynomial.map (T₁ n) (G0' s)) := fun n => by
    rw [map_linearSubst, hτ, hL₁, map_evalRingHom_map_valuationSubringHom, hGt]
  have hγn : ∀ n s', evalRingHom Rg n (γR s') = MvPolynomial.coeff (β s')
      (linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) (MvPolynomial.map (T₁ n) (G0' s))) := fun n s' => by
    rw [← e1, MvPolynomial.coeff_map]
  have hRemn : ∀ n, MvPolynomial.map (evalRingHom Rg n) Rem =
      linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) (MvPolynomial.map (T₁ n) (G0' s)) -
      ∑ s', MvPolynomial.coeff (β s') (linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹)
        (MvPolynomial.map (T₁ n) (G0' s))) • MvPolynomial.map (T₂ n) (G0' s') := fun n => by
    rw [hRem, map_sub, map_sum, e1]
    congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [map_smul_eq_apply_smul_map, map_evalRingHom_map_valuationSubringHom, hGt, hγn]
  choose Cs hCs using fun s' => (hc.mem _).1 (γR s').2
  set C := ∑ s', |Cs s'| with hC
  have hγb : ∀ n s', ‖evalRingHom Rg n (γR s')‖ ≤ Real.exp (C * t n) := fun n s' => by
    refine (hCs s' n).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (hc.tpos n).le))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun s' => |Cs s'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ s'))
  have htB1 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      (1 : ℝ) ^ I.degree ≤ κ₀ := fun s I => by
    have := htB 1 le_rfl hR1 s I
    simp only [one_pow, mul_one] at this ⊢
    exact this
  have hlev : ∀ n α, ‖MvPolynomial.coeff α (MvPolynomial.map (evalRingHom Rg n) Rem)‖ ≤
      max κ₀ (Real.exp (C * t n) * κ₀) := fun n α => by
    rw [hRemn]
    exact norm_coeff_linearSubst_sub_le_of_forall_complete F hS h Gb β hsp G0' hpiv hdeg hR1 hρ q q0 hq hq0 hκ₀ hκ₀ le_rfl hR1
      (Real.exp_pos _).le ht2 htB1 hON (H n) (T₁ n) (T₂ n) (fun y => ⟨hT₁ n y, hT₂ n y⟩) (ha n) (hL n)
      (hτb n) s (fun s' => by rw [← hγn]; exact hγb n s') α
  set lam := (1 + κ₀) / 2 with hlam
  have hκl : κ₀ < lam := by rw [hlam]; linarith
  have hl1 : lam < 1 := by rw [hlam]; linarith
  have hT2 : Tendsto (fun n => Real.exp (C * t n) * κ₀) U (𝓝 κ₀) := by
    have h0 : Tendsto (fun n => C * t n) U (𝓝 0) := by simpa using hc.t0.const_mul C
    have := ((Real.continuous_exp.tendsto 0).comp h0).mul_const κ₀
    simpa using this
  have ev2' := hT2.eventually (Iio_mem_nhds hκl)
  have hRem0 : MvPolynomial.map π Rem = 0 := by
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    refine eq_zero_of_eventually_norm_le_lt_one hc _ lam (by linarith) hl1 ?_
    filter_upwards [ev2'] with n hn2
    have := hlev n α
    rw [MvPolynomial.coeff_map] at this
    exact this.trans (max_le hκl.le hn2.le)
  have hsplit : linearSubst τR L₁ = Rem + ∑ s', γR s' • MvPolynomial.map (valuationSubringHom hc T₂ hT₂) (Gt s') := by
    rw [hRem]; ring
  have := congrArg (MvPolynomial.map π) hsplit
  rw [map_add, hRem0, zero_add, map_linearSubst, map_sum, hL₁, map_proj_map_valuationSubringHom, hGtr] at this
  rw [this]
  refine Submodule.sum_mem _ fun s' _ => ?_
  rw [map_smul_eq_apply_smul_map, map_proj_map_valuationSubringHom, hGtr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', rfl⟩)

end
end WoundStabilization

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WoundStabilization Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.PivotBasisDehomogenization in
theorem frobeniusFiniteFrame_stabilizesOfIsometricPairs {p : ℕ} [Fact p.Prime] {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [CharP M p] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p M κ) (K : Subfield M) (hsph : Desingularization.AbsorbingWords.SphericallyComplete M)
    (h : F.ReducedIdealEqWithUnit) (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K, ‖x - c‖ < ‖x‖) (haK : ∀ r l, F.a r l ∈ K)
    (halK : ∀ c, F.al c ∈ K) (hdK : ∀ a, F.M a a ∈ K) : StabilizesOfIsometricPairs K F.M F.Ibar := by
  classical
  intro H _ _ t U KP _ _ RP πP hcP ι₁ ι₂ hι₁ hι₂ hag τs hτs hτb
  have hON : ∀ (H' : Type u) [NormedField H'] [IsUltrametricDist H'] [CompleteSpace H'] (T : M →+* H'),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T := fun H' _ _ _ T hT => orthonormalXZeroEqOneOfIsometry p M κ F (sphericallyComplete_top hsph) H' T hT
  obtain ⟨d, Gb, β, G0', R, q, q0, β₀, c, hGbI, hsp, hpiv, hdeg, hint, hred, hR1, hρR, hq, hq0, hβ₀, hc0, hc1,
    ht2, htB⟩ := exists_pivotBasis_and_restricted_lifts F (existsLiftOfRelationsXZeroEqOne p) h
  have hκ1 : max (Real.exp (-β₀)) c < 1 :=
    max_lt ((Real.exp_lt_exp.2 (by linarith : -β₀ < 0)).trans_eq Real.exp_zero) hc1
  choose Gt hGt hGtr using fun s => exists_lift_of_isReduction (hred s)
  have ha : ∀ n r l, ι₁ n (F.a r l) = ι₂ n (F.a r l) := fun n r l => hag n _ (haK r l)
  have hL : ∀ n, F.AreLinkedOnGround (ι₁ n) (ι₂ n) := fun n =>
    ⟨fun i => hag n _ (halK _), 0, zero_lt_one, fun c => by rw [hag n _ (halK c), sub_self, norm_zero]⟩
  have htr := fun s => linearSubst_mem_span_of_norm_le_one F (residueNormSubstEqZeroXZeroEqOne p) h hON Gb β hsp G0' hpiv hdeg hR1.le hρR q q0 hq hq0 hc0 hκ1
    ht2 htB hcP ι₁ ι₂ hι₁ hι₂ ha hL τs hτs hτb Gt hGt hGtr s
  have hφ : residueFieldHom hcP ι₂ hι₂ = residueFieldHom hcP ι₁ hι₁ :=
    RingHom.ext fun k => (residueFieldHom_eq_of_eqOn_subfield hcP K himm ι₁ ι₂ hι₁ hι₂ hag k).symm
  rw [hφ] at htr
  have hext := spanMap_eq_span_map_of_pivotBasis (residueFieldHom hcP ι₁ hι₁) F.Ibar Gb β hGbI hsp
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hm := fun n => isLowerUnitriangular_mul_inv_and_mul_eq_one F.tri hMd (ι₁ n) (ι₂ n) (fun a => hag n _ (hdK a))
  refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, ?_⟩
  · have : τs a a = 1 := ext_evalRingHom fun n => by
      have := congrFun (congrFun (hτs n) a) a
      rw [Matrix.map_apply] at this
      rw [this, (hm n).1.1 a, map_one]
    simp [Matrix.map_apply, this]
  · have : τs a l = 0 := ext_evalRingHom fun n => by
      have := congrFun (congrFun (hτs n) a) l
      rw [Matrix.map_apply] at this
      rw [this, (hm n).1.2 a l hal, map_zero]
    simp [Matrix.map_apply, this]
  · intro Q hQ
    rw [hext] at hQ ⊢
    have hle : Submodule.span KP (Set.range fun s => MvPolynomial.map (residueFieldHom hcP ι₁ hι₁) (Gb s)) ≤
        (Submodule.span KP (Set.range fun s => MvPolynomial.map (residueFieldHom hcP ι₁ hι₁) (Gb s))).comap
          (linearSubst (τs.map πP)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      exact htr s
    exact hle hQ

namespace WoundStabilization

private theorem rename_finCast_totalDegreeBounded_isWound_stabilizes {M : Type u} [NormedField M] [IsUltrametricDist M] (K : Subfield M) {m m' : ℕ}
    (hm : m' = m) (Mx' : Matrix (Fin m') (Fin m') M) (Mx : Matrix (Fin m) (Fin m) M)
    (hM : ∀ a l, Mx' a l = Mx (Fin.cast hm a) (Fin.cast hm l)) (J : Set (MvPolynomial (Fin m') (Desingularization.NonarchimedeanAnalysis.NormResidueField M)))
    (hB : WoundFrames.TotalDegreeBounded J) (hW : WoundFrames.IsWound J) (hS : StabilizesOfIsometricPairs K Mx' J) :
    WoundFrames.TotalDegreeBounded (MvPolynomial.rename (Fin.cast hm) '' J) ∧ WoundFrames.IsWound (MvPolynomial.rename (Fin.cast hm) '' J) ∧
      StabilizesOfIsometricPairs K Mx (MvPolynomial.rename (Fin.cast hm) '' J) := by
  subst hm
  have hMM : Mx' = Mx := Matrix.ext fun a l => by simpa using hM a l
  subst hMM
  have hJ : MvPolynomial.rename (Fin.cast (rfl : m' = m')) '' J = J := by
    have : (Fin.cast (rfl : m' = m')) = id := funext fun a => Fin.cast_eq_self a
    rw [this, MvPolynomial.rename_id]; exact Set.image_id J
  rw [hJ]; exact ⟨hB, hW, hS⟩

end WoundStabilization

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WoundStabilization in
theorem limitFrameDatumWoundStable_of_existsAmbientFrame (p : ℕ) [Fact p.Prime] (hA : ExistsAmbientFrame.{u} p) : LimitFrameDatumWoundStable.{u} p := by
  intro E Kb _ _ _ _ _ _ κ _ F T K'' Kc j e e' u'' s b alc ze θ g h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 M1 _ _ _ _ f Bm hf hsph himm hBt hBd hBN
  obtain ⟨F', hm, hM, haK, halK, hdK, hI, hW⟩ := hA E Kb κ F T K'' Kc j e e' u'' s b alc ze θ g h1 h2 h3 h4 h5 h6
    h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 M1 f Bm hf hsph himm hBt hBd hBN
  have himm' : ∀ x : M1, x ≠ 0 → ∃ c ∈ f.fieldRange, ‖x - c‖ < ‖x‖ := fun x hx => by
    obtain ⟨c, hc⟩ := himm x hx; exact ⟨f c, RingHom.mem_fieldRange.2 ⟨c, rfl⟩, hc⟩
  have hS := frobeniusFiniteFrame_stabilizesOfIsometricPairs F' f.fieldRange hsph hI himm' haK halK hdK
  have hB : WoundFrames.TotalDegreeBounded F'.Ibar := ⟨F'.dg, fun G hG => ((hI G).1 hG).1⟩
  exact ⟨_, rename_finCast_totalDegreeBounded_isWound_stabilizes f.fieldRange hm F'.M Bm hM F'.Ibar hB hW hS⟩

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
