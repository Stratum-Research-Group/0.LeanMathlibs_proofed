import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationRigidity
import Desingularization.LogResolution.SphericallyCompleteFields.UnramifiedFrameOfWound
import Desingularization.LogResolution.SphericallyCompleteFields.WoundFrameConditions
open scoped Topology
open MvPolynomial Filter
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.AdditivePolynomials.PivotBasis Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

def StabilizesOfIsometricPairs {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}
    (Mx : Matrix (Fin m) (Fin m) M) (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M))) : Prop :=
  ∀ (H : ℕ → Type u) [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)] (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (KP : Type u) [NormedField KP] [IsUltrametricDist KP] (RP : Subring (∀ n, H n)) (πP : RP →+* KP)
    (hcP : ScaledUltralimitData H t U KP RP πP) (ι₁ ι₂ : ∀ n, M →+* H n) (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖)
    (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖), (∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) →
    ∀ τs : Matrix (Fin m) (Fin m) RP, (∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹) →
      (∀ n a l, ‖(Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹) a l‖ ≤ 1) →
      MemUnitriangularStabilizer (residueFieldHom hcP ι₁ hι₁) J (τs.map πP)

variable (p : ℕ)

def ExistsFrameWithinOneOfStable : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p] (K1 P0 : Subfield M)
    (j m : ℕ) (z : Fin j → K1) (Mx : Matrix (Fin m) (Fin m) M) (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M))),
    (∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x) → (∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ) →
    IsClosed (K1 : Set M) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)) →
    (∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) → DistLtOneOfAdditiveSystem p K1 →
    (∀ a l, a < l → Mx a l = 0) → (∀ a, Mx a a ≠ 0 ∧ Mx a a ∈ K1) →
    TotalDegreeBounded J → IsWound J → StabilizesOfIsometricPairs K1 Mx J →
    (∀ ρ : ℝ, 1 < ρ → ∃ M', IsLowerTriangularOver K1 (fun a => Mx a a) M' ∧ IsFrameDistLE M' Mx ρ) →
    ∃ M', IsLowerTriangularOver K1 (fun a => Mx a a) M' ∧ IsFrameDistLE M' Mx 1

def LimitFrameDatumWoundStable : Prop :=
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
      ∃ J : Set (MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M1)), WoundFrames.TotalDegreeBounded J ∧ WoundFrames.IsWound J ∧ StabilizesOfIsometricPairs f.fieldRange Bm J

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LimitSubringEmbedding
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) {m : ℕ}

theorem tendsto_liftedEquationError_and_dist_embeddings (p : ℕ) [Fact p.Prime] [CharP M p] (hCone : RescaledUltralimitExists.{u})
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M))) (hStabilizesPairs : StabilizesOfIsometricPairs K1 Mx J)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    {nT : ℕ} (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (c : MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hchar : ∀ l, T.IsCharacter (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      MemUnitriangularStabilizer (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R) J g → aeval (entries g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ limitSubringOfSubfield K1 RM πM)
    (ha' : A.map πM * h ∈ T.points KM)
    (xs : Fin r → RM) (hxs : ∀ l, πM (xs l) = aeval (entries (A.map πM * h)) (χ l))
    (Xs : RM) (hXs : πM Xs = evalAdditivePolynomial p d α fun l => aeval (entries (A.map πM * h)) (χ l))
    (P : ℕ → IsometricEmbeddingPair M K1) :
    (∀ l, Tendsto (fun n => ‖liftedEquationError K1 himm Mx (χ l) (P n) ((xs l : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0)) ∧
    Tendsto (fun n => ‖(P n).ι₁ ((Xs : ℕ → M) n) - (P n).ι₂ ((Xs : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0) := by
  classical
  let H : ℕ → Type u := fun n => (P n).Ω
  obtain ⟨KP, nfP, umP, RP, πP, hsurj, hmem, hlim⟩ := hCone H t U htpos
  let hcP : ScaledUltralimitData H t U KP RP πP := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  let ι₁ : ∀ n, M →+* H n := fun n => (P n).ι₁
  let ι₂ : ∀ n, M →+* H n := fun n => (P n).ι₂
  have hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖ := fun n x => (P n).iso₁ x
  have hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖ := fun n x => (P n).iso₂ x
  have hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x := fun n x hx => (P n).ag x hx
  have hτb : ∀ a l n, ‖embeddingRatioMatrix K1 Mx (P n) a l‖ ≤ Real.exp (0 * t n) := fun a l n => by
    rw [zero_mul, Real.exp_zero]; exact norm_embeddingRatioMatrix_apply_le_one K1 Mx hMt hMd happ (P n) a l
  let τs : Matrix (Fin m) (Fin m) RP := fun a l =>
    ofBound hcP (fun n => embeddingRatioMatrix K1 Mx (P n) a l) 0 (hτb a l)
  have hτ : ∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹ := fun n => by
    ext a l; rfl
  have hS := hStabilizesPairs H t U KP RP πP hcP ι₁ ι₂ hι₁ hι₂ hag τs hτ (fun n a l => norm_embeddingRatioMatrix_apply_le_one K1 Mx hMt hMd happ (P n) a l)
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KP := (residueFieldHom hcP ι₁ hι₁).toAlgebra
  have hφ2 : ∀ k, residueFieldHom hcP ι₂ hι₂ k = residueFieldHom hcP ι₁ hι₁ k := fun k =>
    (residueFieldHom_eq_of_eqOn_subfield hcP K1 himm ι₁ ι₂ hι₁ hι₂ hag k).symm
  let j₁ : KM →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField M] KP :=
    { toRingHom := limitFieldHom hcM hcP ι₁ hι₁
      commutes' := fun k => by
        show limitFieldHom hcM hcP ι₁ hι₁ (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k) = residueFieldHom hcP ι₁ hι₁ k
        rw [halgM, limitFieldHom_residueFieldHom_id] }
  let j₂ : KM →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField M] KP :=
    { toRingHom := limitFieldHom hcM hcP ι₂ hι₂
      commutes' := fun k => by
        show limitFieldHom hcM hcP ι₂ hι₂ (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k) = residueFieldHom hcP ι₁ hι₁ k
        rw [halgM, limitFieldHom_residueFieldHom_id, hφ2] }
  have hCP : CharP KP p := by
    have := charP_normResidueField (E := M) p
    exact charP_of_injective_ringHom (residueFieldHom hcP ι₁ hι₁).injective p
  have hh12 : h.map (limitFieldHom hcM hcP ι₁ hι₁) = h.map (limitFieldHom hcM hcP ι₂ hι₂) := by
    ext a l; exact limitFieldHom_eq_of_eqOn_subfield K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag (hh a l)
  have hmv := map_limitFieldHom_eq_ratio_mul K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag Mx hMt hMd Ms hMsK hMsd A hA τs hτ
  have hτa : (A.map πM * h).map j₁ = τs.map πP * (A.map πM * h).map j₂ := by
    show (A.map πM * h).map (limitFieldHom hcM hcP ι₁ hι₁) =
      τs.map πP * (A.map πM * h).map (limitFieldHom hcM hcP ι₂ hι₂)
    rw [Matrix.map_mul, Matrix.map_mul, hh12, ← Matrix.mul_assoc, hmv]
  obtain ⟨E1, E2⟩ := evalAdditivePolynomial_character_eq_of_ratio_mem_stabilizer p T J c χ d α hchar (hstab KP) (hsplit KP) j₁ j₂ _ ha'
    (τs.map πP) hτa hS
  refine ⟨fun l => ?_, ?_⟩
  · have e := E1 l
    rw [← hxs l] at e
    change limitFieldHom hcM hcP ι₁ hι₁ (πM (xs l)) = eval₂ (residueFieldHom hcP ι₁ hι₁)
      (fun z => πP (τs z.1 z.2)) (χ l) + limitFieldHom hcM hcP ι₂ hι₂ (πM (xs l)) at e
    rw [limitFieldHom_apply_proj, limitFieldHom_apply_proj, eval₂_residueFieldHom_eq_evalLiftedCoeffsSeq K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)] at e
    let z : RP := componentwiseSeqHom hcM hcP ι₁ hι₁ (xs l) - componentwiseSeqHom hcM hcP ι₂ hι₂ (xs l) -
      evalLiftedCoeffsSeq K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)
    have hz : πP z = 0 := by
      simp only [z, map_sub, e]; ring
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    congr 2
    show evalRingHom RP n z = _
    simp only [z, map_sub, evalRingHom_componentwiseSeqHom, evalRingHom_evalLiftedCoeffsSeq, liftedEquationError]
    rfl
  · have e := E2
    rw [← hXs] at e
    change limitFieldHom hcM hcP ι₁ hι₁ (πM Xs) = limitFieldHom hcM hcP ι₂ hι₂ (πM Xs) at e
    rw [limitFieldHom_apply_proj, limitFieldHom_apply_proj] at e
    let z : RP := componentwiseSeqHom hcM hcP ι₁ hι₁ Xs - componentwiseSeqHom hcM hcP ι₂ hι₂ Xs
    have hz : πP z = 0 := by simp only [z, map_sub, e, sub_self]
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    rfl

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem aeval_character_mem_limitSubringOfSubfield (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : RescaledUltralimitExists.{u}) (hApproxPairInvariant : ApproxOfEmbeddingPairInvariant.{u} p)
    (hNW : DistLtOneOfAdditiveSystem p K1) {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M))) (hStabilizesPairs : StabilizesOfIsometricPairs K1 Mx J)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    {nT : ℕ} (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (c : MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hAn : IsAnisotropicPrincipalPart p d α) (hchar : ∀ l, T.IsCharacter (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      MemUnitriangularStabilizer (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R) J g → aeval (entries g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ limitSubringOfSubfield K1 RM πM)
    (ha' : A.map πM * h ∈ T.points KM) :
    ∀ l, aeval (entries (A.map πM * h)) (χ l) ∈ limitSubringOfSubfield K1 RM πM := by
  classical
  choose xs hxs using fun l => hcM.surj (aeval (entries (A.map πM * h)) (χ l))
  let Xs : RM := ∑ l, ∑ i ∈ Finset.range (d l + 1),
    valuationSubringHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) (residueLift K1 himm (α l i)) * xs l ^ p ^ i
  have hXs : πM Xs = evalAdditivePolynomial p d α fun l => aeval (entries (A.map πM * h)) (χ l) := by
    simp only [Xs, evalAdditivePolynomial, map_sum, map_mul, map_pow, hxs, halgM, residueFieldHom_eq_proj_residueLift hcM K1 himm]
  have hXn : ∀ n, (Xs : ℕ → M) n = additiveSystemEvalLifted K1 himm p d α (fun l => (xs l : ℕ → M) n) := by
    intro n
    show evalRingHom RM n Xs = _
    simp only [Xs, map_sum, map_mul, map_pow, evalRingHom_valuationSubringHom, additiveSystemEvalLifted, additiveSystemEval, RingHom.id_apply]
    rfl
  have hT := fun P => tendsto_liftedEquationError_and_dist_embeddings K1 himm p hCone htpos ht0 hcM halgM Mx hMt hMd hMK J hStabilizesPairs happ
    Ms hMsK hMsd A hA T c χ d α hchar hstab hsplit h hh ha' xs hxs Xs hXs P
  let e : Option (Fin r) → ℕ → IsometricEmbeddingPair M K1 → ℝ := fun i n Q => match i with
    | some l => ‖liftedEquationError K1 himm Mx (χ l) Q ((xs l : ℕ → M) n)‖
    | none => ‖Q.ι₁ ((Xs : ℕ → M) n) - Q.ι₂ ((Xs : ℕ → M) n)‖
  have hTe : ∀ P : ℕ → IsometricEmbeddingPair M K1, ∀ i, Tendsto (fun n => e i n (P n) ^ (1 / t n)) U (𝓝 0) := by
    intro P i
    cases i with
    | none => exact (hT P).2
    | some l => exact (hT P).1 l
  have hgood := fun C : ℝ => setOf_forall_le_exp_mem_ultrafilter K1 htpos e hTe C
  obtain ⟨n₀, hn₀⟩ := Ultrafilter.nonempty_of_mem (hgood 1)
  have hε1 : Real.exp (-1 * t n₀) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith [htpos n₀] : -1 * t n₀ < 0)).trans_eq Real.exp_zero
  obtain ⟨θ, hθ1, hθ⟩ := exists_lt_one_forall_norm_evalLiftedCoeffs_le K1 himm p hApproxPairInvariant hNW z hz1 hz2 P0 perf onto Mx hMt hMd happ χ d α
    hAn (fun l => (xs l : ℕ → M) n₀) (Real.exp_pos _).le hε1
    (fun Q => ⟨fun l => hn₀ Q (some l), by rw [← hXn]; exact hn₀ Q none⟩)
  intro l
  rw [← hxs l]
  refine mem_limitSubringOfSubfield_of_norm_embedding_sub_le K1 p hApproxPairInvariant z hz1 hz2 hUc hcM (xs l) (le_max_right θ 0) (max_lt hθ1 one_pos)
    (fun C => {n | ∀ Q i, e i n Q ≤ Real.exp (-(C : ℝ) * t n)}) (fun C => hgood C) ?_
  intro C n hn Q
  have hs : Q.ι₁ ((xs l : ℕ → M) n) - Q.ι₂ ((xs l : ℕ → M) n) =
      liftedEquationError K1 himm Mx (χ l) Q ((xs l : ℕ → M) n) +
        evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q)) := by
    simp only [liftedEquationError]; ring
  rw [hs]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (hn Q (some l)).trans (le_max_right _ _)
  · exact (hθ Q l).trans ((le_max_left θ 0).trans (le_max_left _ _))

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem exists_isLowerUnitriangular_mul_eq_one_of_mem_points (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : RescaledUltralimitExists.{u}) (hApproxPairInvariant : ApproxOfEmbeddingPairInvariant.{u} p) (hNW : DistLtOneOfAdditiveSystem p K1) (hTowerBasis : UnipotentTowerIntegralBasisProperties.{u})
    (hIntegralCharVanishing : ExistsIntegralCharacterVanishingOnStabilizer.{u}) (hCharSplitsAniso : CharacterSplitsAnisotropically.{u} p)
    {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M))) (hStabilizesPairs : StabilizesOfIsometricPairs K1 Mx J)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    (hJb : TotalDegreeBounded J) (hW : IsWound J) :
    ∀ (nT : ℕ) (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (h : Matrix (Fin m) (Fin m) KM), IsLowerUnitriangular h →
      EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h → A.map πM * h ∈ T.points KM →
      ∃ h' : Matrix (Fin m) (Fin m) KM, IsLowerUnitriangular h' ∧ EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h' ∧ A.map πM * h' = 1 := by
  haveI := charP_normResidueField (E := M) p
  obtain ⟨mo, hmo⟩ := hTowerBasis.1 m
  have hk : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k ∈ limitSubringOfSubfield K1 RM πM := fun k => by
    rw [halgM]; exact residueFieldHom_id_mem_limitSubringOfSubfield K1 hcM himm k
  intro nT
  induction nT using Nat.strong_induction_on with
  | _ nT ih =>
  intro T h hUT hS ha'
  rcases Nat.eq_zero_or_pos nT with h0 | hpos
  · subst h0
    exact ⟨h, hUT, hS, eq_one_of_mem_points_of_zero_coords T ha'⟩
  obtain ⟨c, hcc, hcne, hstab, -⟩ := hIntegralCharVanishing (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T J mo hmo hpos hJb hW
  obtain ⟨r, e, T', d, α, hr, hre, hAn, hchars, hIm⟩ := hCharSplitsAniso (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T c hcc hcne
  let χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M) := fun l => T'.ξ (Fin.castAdd e l)
  have hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l) :=
    fun R _ _ g hg => (hIm R).2 g hg
  have hxi := aeval_character_mem_limitSubringOfSubfield K1 himm p hCone hApproxPairInvariant hNW z hz1 hz2 P0 perf onto htpos ht0 hUc hcM halgM Mx
    hMt hMd hMK J hStabilizesPairs happ Ms hMsK hMsd A hA T c χ d α hAn hchars hstab hsplit h hS ha'
  set a' := A.map πM * h with ha'def
  let x : Fin (r + e) → KM := Fin.append (fun l => aeval (entries a') (χ l)) (fun _ => 0)
  have hx : ∀ i, x i ∈ limitSubringOfSubfield K1 RM πM := by
    intro i
    induction i using Fin.addCases with
    | left l => simp only [x, Fin.append_left]; exact hxi l
    | right k => simp only [x, Fin.append_right]; exact (limitSubringOfSubfield K1 RM πM).zero_mem
  let s := T'.S.map (aeval x)
  have hsT' : s ∈ T'.points KM := ⟨x, rfl⟩
  have hsUT : IsLowerUnitriangular s := isLowerUnitriangular_matrix_map_aeval T' x
  have hsS : EntriesMemSubring (limitSubringOfSubfield K1 RM πM) s := fun a l => aeval_mem_subring _ hk x hx _
  have hχs : ∀ l, aeval (entries s) (χ l) = aeval (entries a') (χ l) := fun l => by
    simp only [s, χ]; rw [coord_aeval_entries_matrix_map]; simp only [x, Fin.append_left]; rfl
  obtain ⟨g', hg'T', hsg'⟩ := exists_mul_eq_one_of_mem_points T' hsT'
  have hg'inv : g' = s⁻¹ := (Matrix.inv_eq_right_inv hsg').symm
  have ha'T' : a' ∈ T'.points KM := by rw [(hIm KM).1]; exact ha'
  have ha''T' : a' * s⁻¹ ∈ T'.points KM := by rw [← hg'inv]; exact mul_mem_points T' ha'T' hg'T'
  have hsu : IsUnit s.det := by rw [det_eq_one_of_isLowerUnitriangular hsUT]; exact isUnit_one
  have ha'eq : a' = a' * s⁻¹ * s := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsu, Matrix.mul_one]
  have hχ0 : ∀ l, aeval (entries (a' * s⁻¹)) (χ l) = 0 := fun l => by
    have h1 : a' * s⁻¹ ∈ T.points KM := by rw [← (hIm KM).1]; exact ha''T'
    have h2 : s ∈ T.points KM := by rw [← (hIm KM).1]; exact hsT'
    have := hchars l KM (a' * s⁻¹) h1 s h2
    rw [← ha'eq, hχs l] at this
    linear_combination -this
  obtain ⟨T'', hT''⟩ := hTowerBasis.2.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m r e T'
  have ha''T'' : a' * s⁻¹ ∈ T''.points KM := by rw [hT'' KM]; exact ⟨ha''T', hχ0⟩
  have hlt : e < nT := by omega
  refine ih e hlt T'' (h * s⁻¹) (isLowerUnitriangular_mul hUT (isLowerUnitriangular_inv hsUT)) (entriesMemSubring_mul hS (entriesMemSubring_inv hsUT hsS)) ?_
  rw [← Matrix.mul_assoc]; exact ha''T''

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LimitSubringEmbedding

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LimitSubringEmbedding

variable {p : ℕ} [hp : Fact p.Prime]

theorem existsFrameWithinOneOfStable_of_characterSplitsAnisotropically (hTowerBasis : UnipotentTowerIntegralBasisProperties.{u}) (hIntegralCharVanishing : ExistsIntegralCharacterVanishingOnStabilizer.{u}) (hCharSplitsAniso : CharacterSplitsAnisotropically.{u} p) (hApproxPairInvariant : ApproxOfEmbeddingPairInvariant.{u} p) :
    ExistsFrameWithinOneOfStable.{u} p := by
  intro M _ _ _ _ K1 P0 j m z Mx J perf onto hK1c hz hz2 himm hNW hMtri hMdK hJb hW hStabilizesPairs happ
  classical
  have hMt : IsLowerTriangular Mx := hMtri
  have hMd : ∀ a, Mx a a ≠ 0 := fun a => (hMdK a).1
  have hMK : ∀ a, Mx a a ∈ K1 := fun a => (hMdK a).2
  have happ' : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ := by
    intro ρ hρ
    obtain ⟨M', ⟨hd, htri, hK⟩, hW'⟩ := happ ρ hρ
    exact ⟨M', hK, det_ne_zero_of_isLowerTriangular htri (fun a => by rw [hd]; exact hMd a), hW'⟩
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have ht0 : Tendsto t U (𝓝 0) := tendsto_hyperfilter_zero_of_le_inv_succ (fun n => (htpos n).le) (fun n => le_rfl)
  have hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U := fun K =>
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (Filter.mem_atTop K)
  obtain ⟨KM, nfM, umM, RM, πM, hsurj, hmem, hlim⟩ := rescaledUltralimitExists (fun _ : ℕ => M) t U htpos
  let hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM := (residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl)).toAlgebra
  have halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k =
      residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k := fun k => rfl
  choose Ms hMs using fun n => happ (Real.exp (t n))
    (lt_of_eq_of_lt Real.exp_zero.symm (Real.exp_lt_exp.2 (htpos n)))
  have hMsK : ∀ n a l, Ms n a l ∈ K1 := fun n => (hMs n).1.2.2
  have hMsd' : ∀ n a, Ms n a a ≠ 0 := fun n a => by rw [(hMs n).1.1]; exact hMd a
  have hMsd : ∀ n, (Ms n).det ≠ 0 := fun n => det_ne_zero_of_isLowerTriangular (hMs n).1.2.1 (hMsd' n)
  have hAb : ∀ a l n, ‖(Mx * (Ms n)⁻¹) a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul]; exact ((hMs n).2 a l).2
  let A : Matrix (Fin m) (Fin m) RM := fun a l =>
    ofBound hcM (fun n => (Mx * (Ms n)⁻¹) a l) 1 (hAb a l)
  have hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹ := fun n => by ext a l; rfl
  have hAUT : ∀ n, IsLowerUnitriangular (Mx * (Ms n)⁻¹) := fun n =>
    isLowerUnitriangular_mul_inv_of_diag_eq hMt (hMs n).1.2.1 (fun a => ((hMs n).1.1 a).symm) (hMsd' n)
  have haUT : IsLowerUnitriangular (A.map πM) := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have : A a a = 1 := ext_evalRingHom fun n => (hAUT n).1 a
      simp [Matrix.map_apply, this]
    · have : A a l = 0 := ext_evalRingHom fun n => (hAUT n).2 a l hal
      simp [Matrix.map_apply, this]
  obtain ⟨nT, T0, hT0⟩ := hTowerBasis.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m
  have ha0 : A.map πM * 1 ∈ T0.points KM := by rw [Matrix.mul_one, hT0]; exact haUT
  obtain ⟨h', hUT', hS', hinv⟩ := exists_isLowerUnitriangular_mul_eq_one_of_mem_points K1 himm p rescaledUltralimitExists hApproxPairInvariant hNW hTowerBasis hIntegralCharVanishing hCharSplitsAniso z hz hz2
    P0 perf onto htpos ht0 hUc hcM halgM Mx hMt hMd hMK J hStabilizesPairs happ' Ms hMsK hMsd
    A hA hJb hW nT T0 1 isLowerUnitriangular_one (entriesMemSubring_one _) ha0
  have hS'' := fun a l => (Subring.mem_map).1 (hS' a l)
  choose y hy hyπ using hS''
  let hsR : Matrix (Fin m) (Fin m) RM := fun a l =>
    if a = l then 1 else if a < l then 0 else y a l
  have hsRe : ∀ a l, hsR a l = if a = l then 1 else if a < l then 0 else y a l := fun a l => rfl
  have hh' : hsR.map πM = h' := by
    ext a l
    rw [Matrix.map_apply, hsRe]
    split_ifs with h1 h2
    · subst h1; rw [map_one, hUT'.1]
    · rw [map_zero, hUT'.2 a l h2]
    · exact hyπ a l
  have hprod : (A * hsR - 1).map πM = 0 := by
    have := map_sub πM.mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hh', hinv, sub_self]
  have hev : ∀ a l, ∀ᶠ n in (U : Filter ℕ), ‖(((A * hsR - 1) a l : RM) : ℕ → M) n‖ < 1 := by
    intro a l
    have h0 : πM ((A * hsR - 1) a l) = 0 := congrFun (congrFun hprod a) l
    have hl := hcM.lim ((A * hsR - 1) a l)
    rw [h0, norm_zero] at hl
    filter_upwards [(tendsto_order.1 hl).2 1 one_pos] with n hn
    by_contra hge
    rw [not_lt] at hge
    have := Real.one_le_rpow hge (by have := htpos n; positivity : (0 : ℝ) ≤ 1 / t n)
    linarith
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hev a)).exists
  let hs : Matrix (Fin m) (Fin m) M := hsR.map (evalRingHom RM n)
  have hmap : (A * hsR - 1).map (evalRingHom RM n) = Mx * (Ms n)⁻¹ * hs - 1 := by
    have := map_sub (evalRingHom RM n).mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hA n]
  have hclose : ∀ a l, ‖(Mx * (Ms n)⁻¹ * hs - 1) a l‖ < 1 := fun a l => by
    rw [← hmap]; exact hn a l
  have hhsUT : IsLowerUnitriangular hs := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · show evalRingHom RM n (hsR a a) = 1
      rw [hsRe, if_pos rfl, map_one]
    · show evalRingHom RM n (hsR a l) = 0
      rw [hsRe, if_neg hal.ne, if_pos hal, map_zero]
  have hhsK : ∀ a l, hs a l ∈ K1 := fun a l => by
    show evalRingHom RM n (hsR a l) ∈ K1
    rw [hsRe]
    split_ifs
    · rw [map_one]; exact K1.one_mem
    · rw [map_zero]; exact K1.zero_mem
    · exact hy a l n
  exact exists_isLowerTriangularOver_isFrameDistLE_one K1 Mx (Ms n) hs hMt hMd (hMs n).1 hhsUT hhsK hclose

theorem existsFrameWithinOneOfStable : ExistsFrameWithinOneOfStable.{u} p :=
  existsFrameWithinOneOfStable_of_characterSplitsAnisotropically unipotentCoordinateTower_properties existsIntegralCharacterVanishingOnStabilizer characterSplitsAnisotropically_of_prime approxOfEmbeddingPairInvariant

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

variable {p : ℕ} [hp : Fact p.Prime]

theorem existsFrameWithinOneOverUnramified_of_existsFrameWithinOneOfStable (hD : ExistsFrameWithinOneOfStable.{u} p) (hL : LimitFrameDatumWoundStable.{u} p) : ExistsFrameWithinOneOverUnramified.{u} p := by
  intro E Kb _ _ _ _ _ _ κ _ F T K'' Kc j e e' u'' s b alc ze θ g hIb hwd hON hRel hze hrow hT hsph hP hu
    hus hTu hKc htK halc hs0 hlk hmon hco hev hder hcl1 hsep1 haK1 happ
  haveI : CharP Kb p := charP_of_injective_ringHom T.injective p
  have hPB := orthonormalPBasis_properties (p := p)
  set K1 := Kc ⊔ Subfield.closure {θ} with hK1def
  have hvals := exists_norm_eq_forall_pow_root_of_perfectSubfield F T hT K'' hP
  have hK''c : ∀ x ∈ K'', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]; exact subset_closure ((le_sup_left : K'' ≤ K'' ⊔ Subfield.closure (Set.range s)) hx)
  have hsc : ∀ i, s i ∈ Kc := fun i => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range s) ≤ K'' ⊔ _) (Subfield.subset_closure ⟨i, rfl⟩))
  have hKc1 : Kc ≤ K1 := le_sup_left
  have hθ1 : θ ∈ K1 := (le_sup_right : Subfield.closure {θ} ≤ K1) (Subfield.subset_closure rfl)
  have hK''1 : K'' ≤ K1 := fun x hx => hKc1 (hK''c x hx)
  have hs1 : ∀ i, s i ∈ K1 := fun i => hKc1 (hsc i)
  have hP1 : ∀ x ∈ F.P, T x ∈ K1 := fun x hx => hK''1 (hP x hx)
  let zS : Fin j ⊕ Fin e → Kc := fun i => ⟨Sum.elim (fun a => (u'' a : Kb)) s i, by
    rcases i with a | a
    · exact hK''c _ (u'' a).2
    · exact hsc a⟩
  obtain ⟨hzS, hG⟩ := hPB.2.2.1 Kb K'' Kc j e u'' s zS hu hus hKc (fun i => rfl)
  let z : Fin (j + e) → Kc := zS ∘ finSumFinEquiv.symm
  have hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z := isOrthonormalPBasis_comp_equiv finSumFinEquiv.symm zS hzS
  have hzc : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z i : Kb)) :=
    isOrthonormalPBasis_comp_equiv finSumFinEquiv.symm (Sum.elim (fun a => (u'' a : Kb)) s) hus
  have hz1 := hPB.2.1 Kb Kc K1 (j + e) z hKc1 hz hzc hsep1
  let z1 : Fin (j + e) → K1 := fun i => ⟨z i, hKc1 (z i).2⟩
  have hzS1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (z1 ∘ finSumFinEquiv) := isOrthonormalPBasis_comp_equiv finSumFinEquiv z1 hz1
  haveI : CharP K1 p := (RingHom.charP_iff K1.subtype K1.subtype_injective p).2 inferInstance
  obtain ⟨M1, _, _, _, hsphM, himm⟩ := existsMaximalImmediate.{u} K1
  let f : K1 →+* M1 := algebraMap K1 M1
  have hf : ∀ x, ‖f x‖ = ‖x‖ := fun x => norm_algebraMap' M1 x
  haveI : CharP M1 p := charP_of_injective_ringHom f.injective p
  haveI : CompleteSpace M1 := Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius.completeSpace_of_sphericallyComplete hsphM
  have hzM := hPB.2.2.2 K1 M1 f (Fin (j + e)) z1 hf hz1 hsphM himm
  have hzSM := hPB.2.2.2 K1 M1 f (Fin j ⊕ Fin e) (z1 ∘ finSumFinEquiv) hf hzS1 hsphM himm
  have hclo := isClosed_range_of_isometry hcl1 hf
  have himmR : ∀ x : M1, x ≠ 0 → ∃ c ∈ f.fieldRange, ‖x - c‖ < ‖x‖ := fun x hx => by
    obtain ⟨c, hc⟩ := himm x hx; exact ⟨f c, ⟨c, rfl⟩, hc⟩
  have hopb' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => f ⟨u'' a, hK''1 (u'' a).2⟩) (fun i => f ⟨s i, hs1 i⟩)) := by
    convert hzSM using 1
    funext i; rcases i with a | a
    · simp [z1, z, zS]
    · simp [z1, z, zS]
  have hK1clo : (K1 : Set Kb) =
      closure ((K'' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield Kb) : Set Kb) := by
    set X : Subfield Kb := K'' ⊔ Subfield.closure (insert θ (Set.range s))
    have hXK1 : X ≤ K1 := sup_le hK''1 (by
      rw [Subfield.closure_le]; rintro x (rfl | ⟨i, rfl⟩)
      · exact hθ1
      · exact hs1 i)
    apply le_antisymm
    · have : K1 ≤ X.topologicalClosure := by
        refine sup_le ?_ ?_
        · intro x hx
          have hx' : x ∈ closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) := by
            rw [← hKc]; exact hx
          refine closure_mono ?_ hx'
          exact (sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) K'' :
            K'' ⊔ Subfield.closure (Set.range s) ≤ X)
        · rw [Subfield.closure_le, Set.singleton_subset_iff]
          exact X.le_topologicalClosure ((le_sup_right : Subfield.closure _ ≤ X)
            (Subfield.subset_closure (Set.mem_insert _ _)))
      exact fun x hx => this hx
    · exact closure_minimal hXK1 hcl1
  have hNWin := distLtOneOfAdditiveSystem_of_distLtOneOfSimpleRootClosure (Desingularization.LogResolution.ClosureConstructions.WoundFrameDescent.distLtOneOfSimpleRootClosure (p := p)) K'' K1 f hf hclo j e u'' s θ g hK''1 hs1 hθ1 hsph hvals hu hG hopb'
    hmon hco hev hder hK1clo himmR
  choose Mn hMn using fun n : ℕ => happ (shrinkingRadius n) (one_lt_shrinkingRadius n)
  let Nn : ℕ → Matrix (Fin F.m) (Fin F.m) K1 := fun n a l => ⟨Mn n a l, (hMn n).1.2.2 a l⟩
  have hNmap : ∀ n, (Nn n).map K1.subtype = Mn n := fun n => by ext a l; rfl
  have hT0 : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hTM0 : ∀ a, T (F.M a a) ≠ 0 := fun a => (map_ne_zero T).2 (hT0 a)
  have hNdiag : ∀ n a, Nn n a a = ⟨T (F.M a a), hP1 _ (F.diag a).1⟩ := fun n a =>
    Subtype.ext ((hMn n).1.1 a)
  have hNd : ∀ n a, Nn n a a ≠ 0 := fun n a h => hTM0 a (by rw [hNdiag] at h; exact congrArg Subtype.val h)
  have hNt : ∀ n a l, a < l → Nn n a l = 0 := fun n a l h => Subtype.ext ((hMn n).1.2.1 a l h)
  have uM : IsUnit (F.M.map T).det := isUnit_det_map_of_lowerTriangular T F.M hT0 F.tri
  have uN : ∀ n, IsUnit (Nn n).det := fun n => isUnit_det_of_lowerTriangular _ (hNd n) (hNt n)
  have uNs : ∀ n, IsUnit ((Nn n).map K1.subtype).det := fun n => isUnit_det_map_of_lowerTriangular _ _ (hNd n) (hNt n)
  let c : Fin F.m → M1 := fun a => f ⟨T (F.M a a), hP1 _ (F.diag a).1⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (map_ne_zero f).2 fun h => hTM0 a (congrArg Subtype.val h)
  have hAfr : ∀ n, IsLowerTriangularOver ⊤ c ((Nn n).map f) := fun n =>
    ⟨fun a => by simp only [Matrix.map_apply]; rw [hNdiag], fun a l h => by simp [hNt n a l h],
      fun _ _ => trivial⟩
  have hAW : ∀ n n', n ≤ n' → IsFrameDistLE ((Nn n).map f) ((Nn n').map f) (shrinkingRadius n * shrinkingRadius n) := by
    intro n n' h
    have w := isFrameDistLE_trans_mul (le_of_lt (lt_trans one_pos (one_lt_shrinkingRadius n)))
      (le_of_lt (lt_trans one_pos (one_lt_shrinkingRadius n'))) uM (hMn n).2 (isFrameDistLE_symm (hMn n').2)
    rw [← hNmap, ← hNmap] at w
    have w' := (isFrameDistLE_map_iff K1.subtype (fun _ => rfl) _ _ (uN n) (uN n') _).1 w
    refine (isFrameDistLE_map_iff f hf _ _ (uN n) (uN n') _).2 (isFrameDistLE_mono w' ?_)
    exact mul_le_mul_of_nonneg_left (shrinkingRadius_antitone h) (le_of_lt (lt_trans one_pos (one_lt_shrinkingRadius n)))
  obtain ⟨Bm, hBm, hconv⟩ := existsLimitFrameOfSphComplete.{u} M1 F.m c (fun n => (Nn n).map f) (fun n => shrinkingRadius n * shrinkingRadius n) hsphM hc0
    hAfr (fun n n' h => mul_le_mul (shrinkingRadius_antitone h) (shrinkingRadius_antitone h) (le_of_lt (lt_trans one_pos (one_lt_shrinkingRadius _)))
      (le_of_lt (lt_trans one_pos (one_lt_shrinkingRadius _))))
    (fun n => one_le_mul_of_one_le_of_one_le (one_lt_shrinkingRadius n).le (one_lt_shrinkingRadius n).le) exists_shrinkingRadius_mul_self_le hAW
  have hBt : ∀ a l, a < l → Bm a l = 0 := hBm.2.1
  have hBm0 : ∀ a, Bm a a ≠ 0 := fun a => by rw [hBm.1 a]; exact hc0 a
  have uB : IsUnit Bm.det := isUnit_det_of_lowerTriangular Bm hBm0 hBt
  have hlarge : ∀ r : ℝ, 1 < r → ∃ n, IsFrameDistLE ((Nn n).map f) Bm r ∧ shrinkingRadius n ≤ r := by
    intro r hr
    obtain ⟨n₀, hn₀⟩ := hconv r hr
    obtain ⟨n₁, hn₁⟩ := exists_shrinkingRadius_le r hr
    exact ⟨max n₀ n₁, hn₀ _ (le_max_left _ _), (shrinkingRadius_antitone (le_max_right _ _)).trans hn₁⟩
  obtain ⟨J, hJb, hJw, hJs⟩ := hL E Kb κ F T K'' Kc j e e' u'' s b alc ze θ g hIb hwd hON hRel hze hrow hT hsph
    hP hu hus hTu hKc htK halc hs0 hlk hmon hco hev hder hcl1 hsep1 haK1 happ M1 f Bm hf hsphM himm hBt
    (fun a x hx => by rw [hBm.1 a]; exact congrArg f (Subtype.ext hx.symm))
    (fun r hr => by
      obtain ⟨n, h1, h2⟩ := hlarge r hr
      refine ⟨Nn n, hNt n, fun a => by rw [hNdiag], h1, ?_⟩
      rw [hNmap]; exact isFrameDistLE_mono (hMn n).2 h2)
  let ψP : F.P →+* M1 := f.comp ((T.comp F.P.subtype).codRestrict K1 (fun x => hP1 x x.2))
  have hperf : ∀ x ∈ ψP.fieldRange, ∃ y ∈ ψP.fieldRange, y ^ p = x := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨y, hy, hyp⟩ := F.perf a a.2
    exact ⟨ψP ⟨y, hy⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, by
      rw [← map_pow]; congr 1; exact Subtype.ext hyp⟩
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ ψP.fieldRange, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := F.onto r hr
    refine ⟨ψP ⟨x, hx⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, ?_⟩
    show ‖f _‖ = r
    rw [hf]; show ‖T x‖ = r; rw [hT, hxr]
  let z1M : Fin (j + e) → f.fieldRange := fun i => f.rangeRestrictField (z1 i)
  have hz1M : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z1M :=
    isOrthonormalPBasis_map f.rangeRestrictField f.rangeRestrictField_bijective.2 (fun x => hf x) z1 hz1
  have hclR : IsClosed ((f.fieldRange : Subfield M1) : Set M1) := hclo
  obtain ⟨M'', hM''fr, hM''W⟩ := hD M1 f.fieldRange ψP.fieldRange (j + e) F.m z1M Bm J hperf honto hclR hz1M
    hzM himmR hNWin hBt (fun a => ⟨hBm0 a, by rw [hBm.1 a]; exact RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩)
    hJb hJw hJs (fun r hr => by
      obtain ⟨n, h1, -⟩ := hlarge r hr
      exact ⟨(Nn n).map f, ⟨fun a => ((hAfr n).1 a).trans (hBm.1 a).symm,
        fun a l h => (hAfr n).2.1 a l h, fun a l => RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩, h1⟩)
  have hent : ∀ a l, ∃ x : K1, f x = M'' a l := fun a l => RingHom.mem_fieldRange.1 (hM''fr.2.2 a l)
  obtain ⟨N'', hN''⟩ : ∃ N : Matrix (Fin F.m) (Fin F.m) K1, ∀ a l, f (N a l) = M'' a l :=
    ⟨fun a l => Classical.choose (hent a l), fun a l => Classical.choose_spec (hent a l)⟩
  have hN''map : N''.map f = M'' := by ext a l; simp [hN'']
  have hN''diag : ∀ a, N'' a a = ⟨T (F.M a a), hP1 _ (F.diag a).1⟩ := fun a =>
    f.injective (by rw [hN'', hM''fr.1 a]; exact hBm.1 a)
  have hN''t : ∀ a l, a < l → N'' a l = 0 := fun a l h =>
    f.injective (by rw [hN'', map_zero]; exact hM''fr.2.1 a l h)
  have hN''d : ∀ a, N'' a a ≠ 0 := fun a h => hTM0 a (by rw [hN''diag] at h; exact congrArg Subtype.val h)
  have uN'' : IsUnit N''.det := isUnit_det_of_lowerTriangular _ hN''d hN''t
  refine ⟨N''.map K1.subtype, ⟨fun a => by simp [hN''diag], fun a l h => by simp [hN''t a l h],
    fun a l => (N'' a l).2⟩, isFrameDistLE_one_of_forall_one_lt fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hr' : 1 < Real.sqrt r := by rw [Real.lt_sqrt (by norm_num)]; simpa using hr
  obtain ⟨n, h1, h2⟩ := hlarge (Real.sqrt r) hr'
  have w1 := isFrameDistLE_trans_mul zero_le_one (Real.sqrt_nonneg r) uB hM''W (isFrameDistLE_symm h1)
  rw [← hN''map, one_mul] at w1
  have w2 := (isFrameDistLE_map_iff f hf N'' (Nn n) uN'' (uN n) _).1 w1
  have w3 := (isFrameDistLE_map_iff K1.subtype (fun _ => rfl) N'' (Nn n) uN'' (uN n) _).2 w2
  rw [hNmap] at w3
  have uMn : IsUnit (Mn n).det := by rw [← hNmap]; exact uNs n
  have w4 := isFrameDistLE_trans_mul (Real.sqrt_nonneg r) (Real.sqrt_nonneg r) uMn w3 (isFrameDistLE_mono (hMn n).2 h2)
  rwa [Real.mul_self_sqrt hr0.le] at w4

theorem existsFrameWithinOneOverUnramified_of_limitFrameDatum (hL : LimitFrameDatumWoundStable.{u} p) : ExistsFrameWithinOneOverUnramified.{u} p := existsFrameWithinOneOverUnramified_of_existsFrameWithinOneOfStable existsFrameWithinOneOfStable hL

theorem existsEtaleFrameExtensionOfOrthoBasis_of_limitFrameDatum (hMovingWindow : MovingWindowOfIsWoundCompleteTargets.{u} p) (hL : LimitFrameDatumWoundStable.{u} p) : ExistsEtaleFrameExtensionOfOrthoBasis.{u} p :=
  existsEtaleFrameExtension_of_movingWindow_of_withinOne hMovingWindow (existsFrameWithinOneOverUnramified_of_limitFrameDatum hL)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
