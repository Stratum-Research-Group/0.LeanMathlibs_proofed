import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolydiscHull
import Desingularization.LogResolution.AdditivePolynomials.VarsSubsetPBasis
import Desingularization.LogResolution.AdditivePolynomials.BoundedCoefficients
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.OrthonormalFrames.HullOverIsometry
import Desingularization.LogResolution.OrthonormalFrames.RadicialSubstitutionInverse
import Desingularization.LogResolution.AdditivePolynomials.BaseFiberRestriction
import Desingularization.LogResolution.AdditivePolynomials.JoinCoordinates
import Desingularization.CompleteValuedFields.IntegralConstantCoeffLtOne
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
import Desingularization.BoundedPowerSeries.BoundedSeriesSupNorm
import Desingularization.LogResolution.IsometricExtensions.CoeffCloseIntegralCoeffs
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussNormLowerBound
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

namespace FiberCoefficientSubstitution
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y}

private lemma mem_ambientField_of_mem_imageAmbientField (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (c : Z.N₀) : (c : Z.E.Q) ∈ Z.N := by
  have h := Z.Z.cst c ⟨PowerSeries.C c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  rw [← h]; exact Z.Z.mem _

private lemma embedding_mem_ambientField (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (h : K) : Z.E.i (η h) ∈ Z.N := by
  have hm : Z.E.i (η h) ∈ Z.N₀ := by
    rw [Z.N₀_eq]; exact ⟨η h, Y.T.L_le h, rfl⟩
  exact mem_ambientField_of_mem_imageAmbientField Z ⟨_, hm⟩

private lemma coeffFieldEmbedding_mem_and_norm_sub_le (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (x : Y.T.K') {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ m : ℕ, 0 < m → ‖PowerSeries.coeff m (W.ψ x)‖ ≤ r) :
    Z.κ x ∈ Z.N ∧ ‖Z.κ x - Z.E.i x‖ ≤ r := by
  have hmem : ∀ m : ℕ, (-1 : Z.E.Q) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P) ∈ Z.N₀ := by
    intro m
    refine Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _) ?_
    rw [Z.N₀_eq]
    exact ⟨_, Y.T.le₂ (PowerSeries.coeff m (W.ψ x)).2, rfl⟩
  have hx0 : Z.E.i (x : P) ∈ Z.N₀ := by
    rw [Z.N₀_eq]; exact ⟨_, Y.T.le₂ x.2, rfl⟩
  let F : PowerSeries Z.N₀ := PowerSeries.mk fun m => ⟨_, hmem m⟩
  have hFc : ∀ m, ((PowerSeries.coeff m F : Z.N₀) : Z.E.Q) =
      (-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P) := by
    intro m; simp [F]
  have hnF : ∀ m, ‖((PowerSeries.coeff m F : Z.N₀) : Z.E.Q)‖ = ‖PowerSeries.coeff m (W.ψ x)‖ := by
    intro m; rw [hFc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]; rfl
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F : MvPowerSeries Unit Z.N₀) := by
    refine ⟨‖x‖, fun I => ?_⟩
    have e := hnF (I ()); have e2 := W.le x (I ())
    have hI : (coeff I (F : MvPowerSeries Unit Z.N₀)) = PowerSeries.coeff (I ()) F := by
      rw [PowerSeries.coeff_def]; congr 1
    rw [hI]; exact (le_of_eq e).trans e2
  let G : PowerSeries Z.N₀ := F - PowerSeries.C ⟨_, hx0⟩
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G : MvPowerSeries Unit Z.N₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hFb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hκ := Z.κ_eq x ⟨F, hFb⟩ (fun m => hFc m)
  have hadd := Z.Z.add ⟨G, hGb⟩ ⟨PowerSeries.C ⟨_, hx0⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ ⟨F, hFb⟩ (by simp [G])
  have hcst := Z.Z.cst ⟨_, hx0⟩ ⟨PowerSeries.C ⟨_, hx0⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  refine ⟨hκ ▸ Z.Z.mem _, ?_⟩
  rw [hκ, hadd, hcst, add_sub_cancel_right, Z.Z.iso]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hr fun I => ?_
  have hI : (coeff I (G : MvPowerSeries Unit Z.N₀)) = PowerSeries.coeff (I ()) G := by
    rw [PowerSeries.coeff_def]; congr 1
  rw [hI]
  rcases Nat.eq_zero_or_pos (I ()) with h0 | hpos
  · rw [h0]
    have : PowerSeries.coeff 0 G = 0 := by
      apply Subtype.ext
      simp only [G, map_sub, PowerSeries.coeff_zero_C]
      rw [Subfield.coe_sub, hFc 0, pow_zero, one_mul, W.const]
      simp
    rw [this, norm_zero]; exact hr
  · have : PowerSeries.coeff (I ()) G = PowerSeries.coeff (I ()) F := by
      simp only [G, map_sub, PowerSeries.coeff_C, if_neg hpos.ne', sub_zero]
    rw [this]
    exact (le_of_eq (hnF _)).trans (hx _ hpos)
end
end FiberCoefficientSubstitution

namespace FiberCoefficientSubstitution
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y}

private lemma norm_coeff_sub_C_le_of_isLiftToFiber (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) {m : ℕ} (Ψ : K → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q)
    (hl : Z.IsLiftToFiber Ψ l) (c : K) (x : Y.T.K') {ρ0 ρ₃ : ℝ} (h0 : ‖η c - (x : P)‖ ≤ ρ0) (h3 : 0 ≤ ρ₃)
    (hx : ∀ m : ℕ, 0 < m → ‖PowerSeries.coeff m (W.ψ x)‖ ≤ ρ₃) :
    ∀ I, ‖coeff I (Ψ c - C (Z.E.i (η c)))‖ ≤ max ρ0 ρ₃ := by
  have hA := coeffFieldEmbedding_mem_and_norm_sub_le Z x h3 hx
  let xh : Z.N := ⟨_, embedding_mem_ambientField Z c⟩
  let xk : Z.N := ⟨_, hA.1⟩
  have e1 : subst l (Z.taylor xh) = Ψ c := hl.2.1 c xh rfl
  have e2 : subst l (Z.taylor xk) = (C (Z.κ x) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) := hl.2.2.1 x xk rfl
  have hs : HasSubst l := hasSubst_of_constantCoeff_zero fun a => (hl.1 a).2
  have hd : ‖((xh - xk : Z.N) : Z.E.Q)‖ ≤ max ρ0 ρ₃ := by
    have : ((xh - xk : Z.N) : Z.E.Q) = Z.E.i (η c - (x : P)) + (Z.E.i (x : P) - Z.κ x) := by
      simp [xh, xk, map_sub]
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [Z.E.iso]; exact h0
    · rw [← norm_neg, neg_sub]; exact hA.2
  have heq : Ψ c - C (Z.E.i (η c)) = subst l (Z.taylor (xh - xk)) - C ((xh - xk : Z.N) : Z.E.Q) := by
    have hsub := MvPowerSeries.subst_sub hs (Z.taylor xh) (Z.taylor xk)
    rw [map_sub Z.taylor, hsub, e1, e2,
      show ((xh - xk : Z.N) : Z.E.Q) = Z.E.i (η c) - Z.κ x from rfl, map_sub]
    ring
  have hB : 0 ≤ max ρ0 ρ₃ := le_max_of_le_right h3
  intro I
  rw [heq, map_sub]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution.norm_coeff_subst_le (fun a => (hl.1 a).2) (fun a => (hl.1 a).1) hB
      (fun J => (Z.norm_coeff_taylor_le _ J).trans hd) I
  · rw [norm_neg, coeff_C]; split_ifs
    · exact hd
    · rw [norm_zero]; exact hB
end
end FiberCoefficientSubstitution

namespace FiberCoefficientSubstitution

private lemma exists_supNorm_le_lt_one_of_pow {Q : Type u} [NormedField Q] {p : ℕ} [Fact p.Prime] [CharP Q p] {σ : Type}
    (G : MvPowerSeries σ Q) (q : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (h : ∀ I, ‖coeff I (G ^ p ^ q)‖ ≤ R) : ∃ r : ℝ, r < 1 ∧ Desingularization.NonarchimedeanAnalysis.supNorm G ≤ r := by
  have hN : (p ^ q : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine ⟨R ^ ((p ^ q : ℕ) : ℝ)⁻¹, Real.rpow_lt_one hR0 hR1 (by positivity), ?_⟩
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Real.rpow_nonneg hR0 _) fun I => ?_
  have e := h (p ^ q • I)
  rw [Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition.coeff_pow_nsmul_pow_char_pow, norm_pow] at e
  calc ‖coeff I G‖ = (‖coeff I G‖ ^ (p ^ q)) ^ ((p ^ q : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hN).symm
    _ ≤ R ^ ((p ^ q : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast e) (by positivity)

private lemma exists_common_bound_lt_one {n : ℕ} (A : Fin n → Prop) (f : Fin n → ℝ) (h : ∀ m, A m → ∃ r < 1, f m ≤ r) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ m, A m → f m ≤ ρ := by
  classical
  let g : Fin n → ℝ := fun m => if hm : A m then Classical.choose (h m hm) else 0
  have hg1 : ∀ m, g m < 1 := by
    intro m; by_cases hm : A m
    · simp only [g, dif_pos hm]; exact (Classical.choose_spec (h m hm)).1
    · simp only [g, dif_neg hm]; norm_num
  have hg2 : ∀ m, A m → f m ≤ g m := by
    intro m hm; simp only [g, dif_pos hm]; exact (Classical.choose_spec (h m hm)).2
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, by norm_num, fun m => (IsEmpty.false m).elim⟩
  · obtain ⟨m0, hm0⟩ := Finite.exists_max g
    exact ⟨g m0, hg1 m0, fun m hm => (hg2 m hm).trans (hm0 m)⟩

end FiberCoefficientSubstitution

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCoefficientSubstitution in
theorem fiberSystemCloseToConstantAtFlowStart (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : FiberSystemCloseToConstantAtFlowStart k p := by
  intro K P _ _ _ _ _ v _G η n t _s₀ _e₀ j hj _ _ _ Y _ _ _ W Z y Ψ l s e' kst al ρ0 ρ₃ hρ0 hρ3 hal hψ hrem hlam _ hL
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q) p :=
    charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin (n - j)) (R := Z.E.Q)) p
  have hρ3n : 0 ≤ ρ₃ := by
    have := hψ 0 1 one_pos
    rw [map_zero, map_zero, map_zero] at this
    simpa using this
  suffices H : ∀ m : Fin n, (max j s ≤ (m : ℕ) ∧ (m : ℕ) < s + e') → ∃ r < 1,
      Desingularization.NonarchimedeanAnalysis.supNorm (map (Z.E.i : P →+* Z.E.Q) (Ψ (t m)) - C (Z.E.i (η (t m)))) ≤ r by
    obtain ⟨ρ, hρ, hb⟩ := exists_common_bound_lt_one _ _ H
    exact ⟨ρ, hρ, fun m h1 h2 => hb m ⟨h1, h2⟩⟩
  intro m ⟨hm1, hm2⟩
  by_cases hmj : (m : ℕ) = j
  · have htm : t m = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj := by
      unfold Desingularization.LogResolution.ArtinSchreierFlows.lastCoord; congr 1; ext; simp [hmj]
    have hl4 := hL.2.2.2 0
    have hlam0 : Z.E.i ((W.lam : Y.T.K') : P) ≠ 0 := by
      intro h
      have e := Z.E.iso ((W.lam : Y.T.K') : P)
      rw [h, norm_zero] at e
      exact W.lam_mem.2 (Subtype.ext (norm_eq_zero.mp e.symm))
    have heq : map (Z.E.i : P →+* Z.E.Q) (Ψ (t m)) - C (Z.E.i (η (t m))) =
        Z.E.i ((W.lam : Y.T.K') : P) • l (.inr 0) := by
      rw [hl4, smul_inv_smul₀ hlam0, htm]
    refine ⟨‖((W.lam : Y.T.K') : P)‖, hlam (hmj ▸ hm1) (hmj ▸ hm2), ?_⟩
    rw [heq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ ⟨1, (hL.1 _).1⟩, Z.E.iso]
    exact mul_le_of_le_one_right (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hL.1 _).1)
  · obtain ⟨q, hq⟩ := hrem m hm1 hm2 hmj
    let c : kst := ⟨_, hq⟩
    have hb := norm_coeff_sub_C_le_of_isLiftToFiber Z (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l hL (t m ^ p ^ q) (al c)
      (hal c) hρ3n (hψ c)
    have hpow : (map (Z.E.i : P →+* Z.E.Q) (Ψ (t m)) - C (Z.E.i (η (t m)))) ^ p ^ q =
        map (Z.E.i : P →+* Z.E.Q) (Ψ (t m ^ p ^ q)) - C (Z.E.i (η (t m ^ p ^ q))) := by
      rw [sub_pow_char_pow, map_pow, map_pow, map_pow, map_pow, map_pow]
    have hR0 : 0 ≤ max ρ0 ρ₃ := le_max_of_le_right hρ3n
    exact exists_supNorm_le_lt_one_of_pow _ q hR0 (max_lt hρ0 hρ3) (fun I => hpow ▸ hb I)

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsHullOverBase : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (_G : Ground p K v) (ι : K →ₐ[k] P), (∀ g, ‖ι g‖ = v g) → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι) → ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (M : IntermediateField k K)
    (a m : ℕ) (tb : Fin j → M) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), (∀ g : K, g ^ p ^ a ∈ M) →
    (∀ i, (tb i : K) = t (Fin.castLE hj i)) → IsUniversalPolydiscMap p ι M tb Ψ → HullAnchorPremiseFinitelyGenerated k p t j M ι Ψ → HasIndependentIntegralSpan Ψ → IsStrictContraction ι Ψ →
    ∃ (E : BigIsometricExtension k P) (H : PolydiscHull (E.i.comp ι) M (baseSubfield k t j) m) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q),
      (∀ h, Ψ' h = map (E.i : P →+* E.Q) (Ψ h)) ∧ IsHullOver H Ψ'

end

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def PBasisOfFrobeniusPowSubfield : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (kap : Subfield K) (e E0 E1 : ℕ) (hE : E0 + E1 = e) (s : Fin e → kap)
    (N : ℕ), Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s → (∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤) →
    ∀ (kst : Subfield K), kst = Subfield.closure ((Set.range fun c : kap => (c : K) ^ p ^ N) ∪
      Set.range fun i : Fin E0 => (s (Fin.cast hE (Fin.castAdd E1 i)) : K)) →
    ∀ (s0 : Fin E0 → kst) (ss : Fin E1 → kst), (∀ i, (s0 i : K) = s (Fin.cast hE (Fin.castAdd E1 i))) →
      (∀ b, (ss b : K) = (s (Fin.cast hE (Fin.natAdd E0 b)) : K) ^ p ^ N) →
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧ ∃ S : Finset K, Subfield.closure ((kst : Set K) ∪ (S : Set K)) = ⊤

def ExistsTaylorGroundHom : Prop :=
  CharP k p → ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (S : TangentModelData p ι t j) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (kst : Subfield K) (hle : ∀ c ∈ kst, c ∈ S.M) (e0 e'' : ℕ) (s0 : Fin e0 → kst) (ss : Fin e'' → kst)
    (σ0 : Fin e0 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (sg0 : Fin e'' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (ρ : ℝ),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w → (∃ r, FiberSystems.IsArtinSchreierTower p r w) → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) →
    (∀ c : kst, (c : K) ≠ 0 → ‖ι c‖ = 1) → 0 ≤ ρ → ρ < 1 →
    (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ0 i) ∧ S.Φ ⟨(s0 i : K), hle _ (s0 i).2⟩ = baseToAll hj (subst w (σ0 i))) →
    (∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sg0 b) ∧ CoeffNormLeOne (sg0 b)) →
    (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (S.Φ ⟨(ss b : K), hle _ (ss b).2⟩ - baseToAll hj (subst w (sg0 b))) ≤ ρ) →
    ∃ al0 : kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ c, CoeffNormLeOne (al0 c)) ∧ (∀ i, al0 (s0 i) = σ0 i) ∧ (∀ b, al0 (ss b) = sg0 b) ∧
      ∀ c : kst, Desingularization.NonarchimedeanAnalysis.supNorm (S.Φ ⟨(c : K), hle _ c.2⟩ - baseToAll hj (subst w (al0 c))) ≤ ρ

end

namespace FiberCoefficientSubstitution
open Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

private lemma supNorm_pow_le_pow {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E] {f : MvPowerSeries σ E}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (N : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f ^ N) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ N) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ N := by
  induction N with
  | zero => simp only [pow_zero]; exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, le_of_eq Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one⟩
  | succ N ih =>
    refine ⟨by rw [pow_succ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ih.1 hf, ?_⟩
    rw [pow_succ, pow_succ]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le ih.1 hf).trans
      (mul_le_mul_of_nonneg_right ih.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))

private lemma baseToAll_pow {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (N : ℕ) :
    baseToAll hj (f ^ N) = baseToAll hj f ^ N := by
  rw [← baseInclusionAlgHom_apply, map_pow, baseInclusionAlgHom_apply]

end FiberCoefficientSubstitution

namespace FiberCoefficientSubstitution
open Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p j : ℕ}

private lemma supNorm_subst_eq_of_isQuotientPolydisc {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w g) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst w g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  have hw0 : ∀ l, constantCoeff (w l) = 0 := fun l => (hQ.1 l).2
  have hwi : ∀ l, CoeffNormLeOne (w l) := fun l => (hQ.1 l).1
  have hs : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  obtain ⟨hb, hle⟩ := Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.hasBoundedCoeffs_subst_and_supNorm_le hwi hw0 hg
  refine ⟨hb, le_antisymm hle ?_⟩
  obtain ⟨d, bas, hbas, hrep, hnorm⟩ := hQ.2.2.1
  obtain ⟨c1, -, h1⟩ := hrep 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  have hd : Nonempty (Fin d) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact one_ne_zero h1
  obtain ⟨i0⟩ := hd
  classical
  let c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := Pi.single i0 g
  have hcb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i) := fun i => by
    by_cases h : i = i0
    · subst h; simp only [c, Pi.single_eq_same]; exact hg
    · simp only [c, Pi.single_eq_of_ne h]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  have e := hnorm c hcb i0
  have hsum : (∑ i', subst w (c i') * bas i') = subst w g * bas i0 := by
    rw [Finset.sum_eq_single i0]
    · simp only [c, Pi.single_eq_same]
    · intro b _ hb
      simp only [c, Pi.single_eq_of_ne hb]
      rw [← MvPowerSeries.substAlgHom_apply hs, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [c, Pi.single_eq_same] at e
  rw [hsum] at e
  refine e.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le hb ⟨1, hbas i0⟩).trans ?_)
  exact mul_le_of_le_one_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbas i0))

end
end FiberCoefficientSubstitution

namespace FiberCoefficientSubstitution

section
variable {p : ℕ} [Fact p.Prime]

private lemma coeff_pow_char_pow_eq_zero_of_not_dvd {σ : Type} {R : Type u} [CommRing R] [CharP R p] (f : MvPowerSeries σ R)
    (N : ℕ) {K : σ →₀ ℕ} {m : σ} (h : ¬ p ^ N ∣ K m) : coeff K (f ^ p ^ N) = 0 := by
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero f N, coeff_map,
    coeff_expand_of_not_dvd (p := p ^ N) _ _ h, map_zero]

private lemma dvd_of_coeff_mul_ne_zero {n j q : ℕ} {R : Type u} [CommRing R] {F G : MvPowerSeries (Fin n) R}
    (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F)
    (hG : ∀ K, coeff K G ≠ 0 → ∀ m : Fin n, j ≤ (m : ℕ) → q ∣ K m) :
    ∀ K, coeff K (F * G) ≠ 0 → ∀ m : Fin n, j ≤ (m : ℕ) → q ∣ K m := by
  classical
  intro K hK m hm
  rw [coeff_mul] at hK
  obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
  have hab : ab.1 + ab.2 = K := by simpa using hab
  have ha : coeff ab.1 F ≠ 0 := left_ne_zero_of_mul hne
  have hb : coeff ab.2 G ≠ 0 := right_ne_zero_of_mul hne
  have ha0 : ab.1 m = 0 := by
    by_contra h
    have := hF ab.1 ha m (Finsupp.mem_support_iff.mpr h)
    simp only [Set.mem_ofPred_eq] at this; omega
  rw [← hab, Finsupp.add_apply, ha0, zero_add]
  exact hG ab.2 hb m hm

private lemma mem_closure_prod_pBasis_mul_pow {L : Type u} [Field L] [CharP L p] {σ : Type} [Fintype σ] [DecidableEq σ]
    (u : σ → L) (hu : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p u) (N : ℕ) (x : L) :
    x ∈ AddSubmonoid.closure {y | ∃ (E : σ → ℕ) (b : L), y = (∏ m, u m ^ E m) * b ^ p ^ N} := by
  induction N generalizing x with
  | zero => exact AddSubmonoid.subset_closure ⟨0, x, by simp⟩
  | succ N ih =>
    refine AddSubmonoid.closure_induction (fun y hy => ?_) (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
      (ih x)
    obtain ⟨E, b, rfl⟩ := hy
    obtain ⟨a, ha, -⟩ := hu b
    rw [ha, sum_pow_char_pow, Finset.mul_sum]
    refine sum_mem fun I _ => AddSubmonoid.subset_closure ⟨fun m => E m + p ^ N * (I m : ℕ), a I, ?_⟩
    rw [mul_pow, ← pow_mul, ← pow_succ', ← mul_assoc]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [pow_add, ← pow_mul, mul_comm (p ^ N)]

end
end FiberCoefficientSubstitution

namespace FiberCoefficientSubstitution
open Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

section
variable {p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

private noncomputable def substInclusionRingHom (hj : j ≤ n) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : HasSubst w) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  (baseInclusionAlgHom hj).toRingHom.comp (MvPowerSeries.substAlgHom (R := P) hs).toRingHom

private lemma apply_eq_baseToAll_subst (hj : j ≤ n) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : HasSubst w) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    substInclusionRingHom hj hs g = baseToAll hj (subst w g) := by
  show baseInclusionAlgHom hj (MvPowerSeries.substAlgHom hs g) = _
  rw [baseInclusionAlgHom_apply, MvPowerSeries.substAlgHom_apply]

private lemma varsSubset_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (baseToAll hj f) := by
  intro I hI m hm
  rw [coeff_baseToAll] at hI
  split_ifs at hI with hR
  · exact hR m hm
  · exact absurd rfl hI

private lemma supNorm_baseToAll_subst_eq (hj : j ≤ n) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (subst w g)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj (subst w g)) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  obtain ⟨hb, he⟩ := supNorm_subst_eq_of_isQuotientPolydisc hQ hg
  exact ⟨hasBoundedCoeffs_baseToAll hj hb, (supNorm_baseToAll hj hb).trans he⟩

private theorem exists_hasIntegralCoeffs_baseToAll_subst_of_pBasis [CompleteSpace P] [CharP P p] {L : Type u} [Field L] [CharP L p] {σ : Type}
    [Fintype σ] [DecidableEq σ] (u : σ → L) (hu : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p u) (A : L →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j ≤ n)
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) (τ : σ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hAu : ∀ m, A (u m) = baseToAll hj (subst w (τ m))) (hA1 : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A y) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (A y) ≤ 1) :
    ∀ y, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ A y = baseToAll hj (subst w g) := by
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin j) (R := P)) p
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) p := charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin n) (R := P)) p
  have hw0 : ∀ l, constantCoeff (w l) = 0 := fun l => (hQ.1 l).2
  have hs : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  set Ψw := substInclusionRingHom hj hs with hΨw
  have hΨ : ∀ g, Ψw g = baseToAll hj (subst w g) := apply_eq_baseToAll_subst hj hs
  have hM : ∀ E : σ → ℕ, A (∏ m, u m ^ E m) = Ψw (∏ m, τ m ^ E m) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∏ m, τ m ^ E m) := by
    intro E
    refine ⟨?_, Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_prod _ _ fun m _ => Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_pow (hτ m) _⟩
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [map_pow, map_pow, hAu, hΨ]
  have hdvd : ∀ (N : ℕ) (y : L) (K : Fin n →₀ ℕ), coeff K (A y) ≠ 0 → ∀ m : Fin n, j ≤ (m : ℕ) →
      p ^ N ∣ K m := by
    intro N y
    refine AddSubmonoid.closure_induction (motive := fun y _ => ∀ (K : Fin n →₀ ℕ), coeff K (A y) ≠ 0 →
      ∀ m : Fin n, j ≤ (m : ℕ) → p ^ N ∣ K m) (fun x hx => ?_) ?_ (fun a b _ _ ha hb => ?_)
      (mem_closure_prod_pBasis_mul_pow u hu N y)
    · obtain ⟨E, b, rfl⟩ := hx
      rw [map_mul, map_pow, (hM E).1, hΨ]
      refine dvd_of_coeff_mul_ne_zero (varsSubset_baseToAll hj _) fun K hK m _ => ?_
      by_contra hnd
      exact hK (coeff_pow_char_pow_eq_zero_of_not_dvd _ N hnd)
    · intro K hK; rw [map_zero, map_zero] at hK; exact absurd rfl hK
    · intro K hK m hm
      rw [map_add, map_add] at hK
      by_cases h1 : coeff K (A a) = 0
      · rw [h1, zero_add] at hK; exact hb K hK m hm
      · exact ha K h1 m hm
  have hOnly : ∀ y, Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (A y) := by
    intro y K hK m hm
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_lt] at hlt
    have h1 := hdvd (K m) y K hK m hlt
    have h2 : K m ≠ 0 := Finsupp.mem_support_iff.mp hm
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1) (not_le.mpr (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
  obtain ⟨e, c, hc1, hq⟩ := hQ.2.2.2
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc1 one_pos
  have hgood : ∀ (N' : ℕ) (y : L), ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (A y - Ψw g) ≤ c' ^ p ^ N' := by
    intro N' y
    refine AddSubmonoid.closure_induction (motive := fun y _ => ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (A y - Ψw g) ≤ c' ^ p ^ N')
      (fun x hx => ?_) ?_ (fun a b _ _ ha hb => ?_) (mem_closure_prod_pBasis_mul_pow u hu (e + N') y)
    · obtain ⟨E, b, rfl⟩ := hx
      set f := fiberCoeff hj (A b) 0 with hf
      have hAb : A b = baseToAll hj f := (baseToAll_fiberCoeff_zero_of_varsSubset hj (hOnly b)).symm
      have hfi : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f := fun J => by
        rw [hf, coeff_eq_coeff_mapDomain_add_mapDomain]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hA1 b).1 _).trans (hA1 b).2
      obtain ⟨g₀, hg₀, hδ⟩ := hq f hfi
      set δ := f ^ p ^ e - subst w g₀ with hδdef
      have hδb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ⟨1, hfi⟩ _) (supNorm_subst_eq_of_isQuotientPolydisc hQ ⟨1, hg₀⟩).1
      refine ⟨(∏ m, τ m ^ E m) * g₀ ^ p ^ N', Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_mul (hM E).2
        (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_pow hg₀ _), ?_⟩
      have hsplit : A ((∏ m, u m ^ E m) * b ^ p ^ (e + N')) - Ψw ((∏ m, τ m ^ E m) * g₀ ^ p ^ N') =
          Ψw (∏ m, τ m ^ E m) * baseToAll hj (δ ^ p ^ N') := by
        have hfe : f ^ p ^ (e + N') = (subst w g₀ + δ) ^ p ^ N' := by
          rw [hδdef, add_sub_cancel, pow_add, pow_mul]
        have hsp : (subst w g₀) ^ p ^ N' = subst w (g₀ ^ p ^ N') := by
          rw [← MvPowerSeries.substAlgHom_apply hs, ← MvPowerSeries.substAlgHom_apply hs, map_pow]
        have h1 : A ((∏ m, u m ^ E m) * b ^ p ^ (e + N')) = Ψw (∏ m, τ m ^ E m) * baseToAll hj (f ^ p ^ (e + N')) := by
          rw [map_mul, map_pow, (hM E).1, hAb, baseToAll_pow]
        have h2 : f ^ p ^ (e + N') = subst w (g₀ ^ p ^ N') + δ ^ p ^ N' := by
          rw [hfe, add_pow_char_pow, hsp]
        have h3 : Ψw ((∏ m, τ m ^ E m) * g₀ ^ p ^ N') = Ψw (∏ m, τ m ^ E m) * baseToAll hj (subst w (g₀ ^ p ^ N')) := by
          rw [map_mul, hΨ (g₀ ^ p ^ N')]
        rw [h1, h2, h3, baseToAll_add]; ring
      rw [hsplit]
      have hMb := supNorm_baseToAll_subst_eq hj hQ (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hM E).2)
      have hdb := supNorm_pow_le_pow hδb (p ^ N')
      rw [← hΨ] at hMb
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le hMb.1 (hasBoundedCoeffs_baseToAll hj hdb.1)).trans ?_
      rw [hMb.2, supNorm_baseToAll hj hdb.1]
      refine (mul_le_of_le_one_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.HasIntegralCoeffs.supNorm_le_one (hM E).2)).trans ?_
      exact hdb.2.trans (pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (hδ.trans (le_max_left _ _)) _)
    · refine ⟨0, Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_zero, ?_⟩
      rw [map_zero, map_zero, sub_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; positivity
    · obtain ⟨g1, hg1, h1⟩ := ha
      obtain ⟨g2, hg2, h2⟩ := hb
      refine ⟨g1 + g2, Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_add hg1 hg2, ?_⟩
      have e1 : A (a + b) - Ψw (g1 + g2) = (A a - Ψw g1) + (A b - Ψw g2) := by rw [map_add, map_add]; ring
      have hb1 : ∀ g, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψw g) := fun g hg => by
        rw [hΨ]; exact (supNorm_baseToAll_subst_eq hj hQ ⟨1, hg⟩).1
      rw [e1]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hA1 a).1 (hb1 _ hg1))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hA1 b).1 (hb1 _ hg2))).trans (max_le h1 h2)
  intro y
  choose gs hgs hgsb using fun N' => hgood N' y
  have hΨb : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψw g) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Ψw g) = Desingularization.NonarchimedeanAnalysis.supNorm g := fun g hg => by
    rw [hΨ]; exact supNorm_baseToAll_subst_eq hj hQ hg
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ N' ≥ N, c' ^ p ^ N' < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc'1
    refine ⟨N, fun N' hN' => lt_of_le_of_lt ?_ hN⟩
    exact pow_le_pow_of_le_one hc'0 hc'1.le ((hN'.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le))
  let gb : ℕ → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin j) (P := P) := fun N' => ⟨gs N', ⟨1, hgs N'⟩⟩
  have hdist : ∀ a b : ℕ, dist (gb a) (gb b) ≤ max (c' ^ p ^ a) (c' ^ p ^ b) := by
    intro a b
    rw [dist_eq_norm]
    show Desingularization.NonarchimedeanAnalysis.supNorm (gs a - gs b) ≤ _
    have hab : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (gs a - gs b) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, hgs a⟩ ⟨1, hgs b⟩
    rw [← (hΨb _ hab).2, map_sub]
    have e1 : Ψw (gs a) - Ψw (gs b) = (A y - Ψw (gs b)) - (A y - Ψw (gs a)) := by ring
    rw [e1]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hA1 y).1 (hΨb _ ⟨1, hgs b⟩).1)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hA1 y).1 (hΨb _ ⟨1, hgs a⟩).1)).trans ?_
    rw [max_comm]; exact max_le_max (hgsb a) (hgsb b)
  have hcs : CauchySeq gb := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hsmall ε hε
    exact ⟨N, fun m hm => (hdist m N).trans_lt (max_lt (hN m hm) (hN N le_rfl))⟩
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcs
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.2
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ N' ≥ N, Desingularization.NonarchimedeanAnalysis.supNorm (gs N' - (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hG ε hε
    exact ⟨N, fun N' hN' => by have := hN N' hN'; rw [dist_eq_norm] at this; exact this⟩
  have hzero : Desingularization.NonarchimedeanAnalysis.supNorm (A y - Ψw G) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    obtain ⟨N1, hN1⟩ := hsmall ε hε
    obtain ⟨N2, hN2⟩ := hlim ε hε
    set N := max N1 N2
    have e1 : A y - Ψw G = (A y - Ψw (gs N)) + Ψw (gs N - G) := by rw [map_sub]; ring
    have hdb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (gs N - (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, hgs N⟩ hGb
    rw [e1, zero_add]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hA1 y).1 (hΨb _ ⟨1, hgs N⟩).1) (hΨb _ hdb).1).trans ?_
    rw [(hΨb _ hdb).2]
    exact max_le ((hgsb N).trans (hN1 N (le_max_left _ _)).le) (hN2 N (le_max_right _ _)).le
  have heq : A y = Ψw G := sub_eq_zero.mp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hA1 y).1 (hΨb _ hGb).1) hzero)
  refine ⟨G, ?_, by rw [heq, hΨ]⟩
  refine Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_of_supNorm_le_one hGb ?_
  rw [← (hΨb _ hGb).2, ← heq]; exact (hA1 y).2

end
end FiberCoefficientSubstitution

namespace FiberCoefficientSubstitution
open Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

private lemma eq_of_baseToAll_subst_eq {P : Type u} [NormedField P] [IsUltrametricDist P] {p n j : ℕ} [Fact p.Prime] (hj : j ≤ n)
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) {g1 g2 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g1) (h2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g2)
    (h : baseToAll hj (subst w g1) = baseToAll hj (subst w g2)) : g1 = g2 := by
  have hs : HasSubst w := hasSubst_of_constantCoeff_zero fun l => (hQ.1 l).2
  have hb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub h1 h2
  have e : baseToAll hj (subst w (g1 - g2)) = 0 := by
    rw [MvPowerSeries.subst_sub hs, baseToAll_sub, h, sub_self]
  have := (supNorm_baseToAll_subst_eq hj hQ hb).2
  rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact sub_eq_zero.mp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb this.symm)

end FiberCoefficientSubstitution

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCoefficientSubstitution Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap in
theorem existsTaylorGroundHom (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : ExistsTaylorGroundHom k p := by
  intro hch K P _ _ _ _ _ ι n t j hj S w kst hle e0 e'' s0 ss σ0 sg0 ρ hP hQ _ hpb htriv hρ0 hρ1 hσ0 hsg hsgb
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hs : HasSubst w := hasSubst_of_constantCoeff_zero fun l => (hQ.1 l).2
  let ιk : kst →+* P := ι.toRingHom.comp kst.subtype
  let L : Subfield P := ιk.fieldRange
  let eL : kst ≃+* L := ιk.rangeRestrictFieldEquiv
  have heL : ∀ c : kst, ((eL c : L) : P) = ι c := fun c => rfl
  have : CharP L p := Subfield.charP L p
  have hnormL : ∀ y : L, y ≠ 0 → ‖y‖ = 1 := by
    intro y hy
    have e1 : (y : P) = ι (eL.symm y : K) := by rw [← heL, RingEquiv.apply_symm_apply]
    show ‖(y : P)‖ = 1
    rw [e1]
    refine htriv _ ?_
    intro h0
    apply hy
    have : eL.symm y = 0 := Subtype.ext h0
    rw [← eL.apply_symm_apply y, this, map_zero]
  have hnormL1 : ∀ y : L, ‖y‖ ≤ 1 := fun y => by
    by_cases hy : y = 0
    · rw [hy, norm_zero]; exact zero_le_one
    · rw [hnormL y hy]
  let u : Fin e0 ⊕ Fin e'' → L := fun m => eL (Sum.elim s0 ss m)
  have hupb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p u := by
    intro y
    obtain ⟨a, ha, hu⟩ := hpb (eL.symm y)
    refine ⟨fun I => eL (a I), ?_, fun b hb => ?_⟩
    · rw [← eL.apply_symm_apply y, ha, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_prod, map_pow]
      simp only [map_pow, u]
    · have := hu (fun I => eL.symm (b I)) (by
        apply eL.injective
        rw [eL.apply_symm_apply, hb, map_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [map_mul, map_prod, map_pow, RingEquiv.apply_symm_apply, u])
      funext I
      rw [← this]; simp
  have hON : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u := by
    refine ⟨fun y => (hupb y).exists.imp fun a ha => ha, fun a J => ⟨?_, fun m => hnormL1 _⟩⟩
    by_cases haJ : a J = 0
    · rw [haJ, norm_zero, zero_pow (Fact.out : p.Prime).ne_zero]; exact norm_nonneg _
    · rw [hnormL _ haJ, one_pow]
      have hne : (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) ≠ 0 := by
        intro h0
        obtain ⟨a0, -, huniq⟩ := hupb 0
        have e1 := huniq a h0.symm
        have e2 := huniq (fun _ => 0) (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
        exact haJ (by rw [e1, ← e2])
      rw [hnormL _ hne]
  let φ₀ : kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
    { toFun := fun c => S.Φ ⟨c, hle _ c.2⟩
      map_one' := by rw [← S.Φ.map_one]; rfl
      map_mul' := fun a b => by show S.Φ _ = S.Φ _ * S.Φ _; rw [← map_mul]; rfl
      map_zero' := by rw [← S.Φ.map_zero]; rfl
      map_add' := fun a b => by show S.Φ _ = S.Φ _ + S.Φ _; rw [← map_add]; rfl }
  have hφ₀b : ∀ c, φ₀ c ∈ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) := fun c =>
    (⟨‖ι c‖, fun I => S.vc.contr _ I⟩ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ ⟨c, hle _ c.2⟩))
  let φ : L →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P) := (φ₀.codRestrict _ hφ₀b).comp eL.symm.toRingHom
  have hφv : ∀ y : L, ((φ y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) =
      S.Φ ⟨(eL.symm y : K), hle _ (eL.symm y).2⟩ := fun y => rfl
  have hφle : ∀ y, ‖φ y‖ ≤ ‖y‖ := by
    intro y
    rw [Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_boundedSeries_eq_supNorm, hφv]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => (S.vc.contr _ I).trans (le_of_eq ?_)
    show ‖ι (eL.symm y : K)‖ = ‖(y : P)‖
    rw [← heL, RingEquiv.apply_symm_apply]
  have hzb : ∀ b, baseToAll hj (subst w (sg0 b)) - S.Φ ⟨(ss b : K), hle _ (ss b).2⟩ ∈
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) := fun b =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (supNorm_baseToAll_subst_eq hj hQ (hsg b).1).1 ⟨_, fun I => S.vc.contr _ I⟩ :)
  let z : Fin e0 ⊕ Fin e'' → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P) := Sum.elim (fun _ => 0) fun b => ⟨_, hzb b⟩
  have hz : ∀ m, ‖z m‖ ≤ ρ := by
    rintro (i | b)
    · show ‖(0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P))‖ ≤ ρ
      rw [norm_zero]; exact hρ0
    · show Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj (subst w (sg0 b)) - S.Φ ⟨(ss b : K), hle _ (ss b).2⟩) ≤ ρ
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg, neg_sub]; exact hsgb b
  obtain ⟨T, hT, -⟩ := Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap (p := p) L (Fin e0 ⊕ Fin e'') u hON
  obtain ⟨φ', hφ'u, hφ'le, -⟩ := (Desingularization.LogResolution.FiberSystems.ringHomUniqueAndDisplaced (p := p) L (Fin e0 ⊕ Fin e'') u hON
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) φ hφle).2 inferInstance T hT z ρ hρ0 hρ1 hz
  let A : L →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)).val.toRingHom.comp φ'
  have hAv : ∀ y, A y = ((φ' y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := fun y => rfl
  have hι1 : ∀ c : kst, ‖ι (c : K)‖ ≤ 1 := fun c => by
    by_cases h0 : (c : K) = 0
    · rw [h0, map_zero, norm_zero]; exact zero_le_one
    · rw [htriv _ h0]
  have hσi : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ0 i) := by
    intro i
    refine Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_of_supNorm_le_one (hσ0 i).1 ?_
    rw [← (supNorm_baseToAll_subst_eq hj hQ (hσ0 i).1).2, ← (hσ0 i).2]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => (S.vc.contr _ I).trans (hι1 (s0 i))
  let τ : Fin e0 ⊕ Fin e'' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := Sum.elim σ0 sg0
  have hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) := by
    rintro (i | b)
    · exact hσi i
    · exact (hsg b).2
  have hAu : ∀ m, A (u m) = baseToAll hj (subst w (τ m)) := by
    rintro (i | b)
    · rw [hAv, hφ'u, Subalgebra.coe_add]
      show ((φ (u (Sum.inl i)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) + 0 = _
      rw [add_zero, hφv]
      show S.Φ ⟨(eL.symm (eL (s0 i)) : K), _⟩ = _
      simp only [RingEquiv.symm_apply_apply]
      exact (hσ0 i).2
    · rw [hAv, hφ'u, Subalgebra.coe_add]
      show ((φ (u (Sum.inr b)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) +
        (baseToAll hj (subst w (sg0 b)) - S.Φ ⟨(ss b : K), hle _ (ss b).2⟩) = _
      rw [hφv]
      simp only [u, Sum.elim_inr, RingEquiv.symm_apply_apply]
      rw [add_sub_cancel]; rfl
  have hA1 : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A y) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (A y) ≤ 1 := by
    intro y
    refine ⟨(φ' y).2, ?_⟩
    have h1 : ‖φ' y‖ ≤ 1 := by
      have e1 : φ' y = (φ' y - φ y) + φ y := by ring
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hφ'le y).trans ((mul_le_of_le_one_left (norm_nonneg _) hρ1.le).trans (hnormL1 y))
      · exact (hφle y).trans (hnormL1 y)
    exact h1
  have hR := exists_hasIntegralCoeffs_baseToAll_subst_of_pBasis u hupb A hj hQ τ hτ hAu hA1
  choose G hG hGe using hR
  have hinj := fun {g1 g2 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g1) (h2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g2) h => eq_of_baseToAll_subst_eq hj hQ h1 h2 h
  have hGb : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G y) := fun y => ⟨1, hG y⟩
  let al0 : kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
    { toFun := fun c => G (eL c)
      map_one' := hinj (hGb _) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (by
        rw [← hGe, map_one, map_one, ← apply_eq_baseToAll_subst hj hs, map_one])
      map_mul' := fun a b => hinj (hGb _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hGb _) (hGb _)) (by
        rw [← hGe, map_mul, map_mul, hGe, hGe, ← apply_eq_baseToAll_subst hj hs, ← apply_eq_baseToAll_subst hj hs, ← apply_eq_baseToAll_subst hj hs,
          map_mul])
      map_zero' := hinj (hGb _) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero (by
        rw [← hGe, map_zero, map_zero, ← apply_eq_baseToAll_subst hj hs, map_zero])
      map_add' := fun a b => hinj (hGb _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (hGb _) (hGb _)) (by
        rw [← hGe, map_add, map_add, hGe, hGe, ← apply_eq_baseToAll_subst hj hs, ← apply_eq_baseToAll_subst hj hs, ← apply_eq_baseToAll_subst hj hs,
          map_add]) }
  refine ⟨al0, fun c => hG _, fun i => ?_, fun b => ?_, fun c => ?_⟩
  · refine hinj (hGb _) ⟨1, hσi i⟩ ?_
    show baseToAll hj (subst w (G (u (Sum.inl i)))) = _
    rw [← hGe, hAu]; rfl
  · refine hinj (hGb _) ⟨1, (hsg b).2⟩ ?_
    show baseToAll hj (subst w (G (u (Sum.inr b)))) = _
    rw [← hGe, hAu]; rfl
  · show Desingularization.NonarchimedeanAnalysis.supNorm (S.Φ ⟨(c : K), hle _ c.2⟩ - baseToAll hj (subst w (G (eL c)))) ≤ ρ
    rw [← hGe, hAv]
    have e1 : S.Φ ⟨(c : K), hle _ c.2⟩ = ((φ (eL c) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
      rw [hφv]; simp only [RingEquiv.symm_apply_apply]
    rw [e1]
    calc Desingularization.NonarchimedeanAnalysis.supNorm (((φ (eL c) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) -
          ((φ' (eL c) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
        = Desingularization.NonarchimedeanAnalysis.supNorm (-(((φ' (eL c) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) -
          ((φ (eL c) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (σ := Fin n) (P := P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))) := by rw [neg_sub]
      _ = ‖φ' (eL c) - φ (eL c)‖ := by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg]; rfl
      _ ≤ ρ := by exact (hφ'le _).trans (mul_le_of_le_one_right hρ0 (hnormL1 _))

namespace FiberCoefficientSubstitution
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.PBasisDegree.PDegree

private lemma mem_subringClosure_pow_union_pBasis (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p] {e : ℕ} (gs : Fin e → F)
    (hgs : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p gs) (m : ℕ) (c : F) :
    c ∈ Subring.closure (Set.range (fun x : F => x ^ p ^ m) ∪ Set.range gs) := by
  induction m generalizing c with
  | zero => exact Subring.subset_closure (Or.inl ⟨c, by simp⟩)
  | succ m ih =>
    have hF : Subring.closure (Set.range (fun x : F => x ^ p ^ m) ∪ Set.range gs) ≤
        (Subring.closure (Set.range (fun x : F => x ^ p ^ (m + 1)) ∪ Set.range gs)).comap (frobenius F p) := by
      rw [Subring.closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
      · refine Subring.subset_closure (Or.inl ⟨x, ?_⟩)
        simp only [frobenius_def]; rw [← pow_mul, pow_succ]
      · rw [SetLike.mem_coe, Subring.mem_comap, frobenius_def]
        exact _root_.pow_mem (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self (f := gs) i))) _
    obtain ⟨d, hd, -⟩ := hgs c
    rw [hd]
    refine sum_mem fun I _ => mul_mem ?_ ?_
    · unfold pMonomial
      exact prod_mem fun i _ => _root_.pow_mem
        (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self (f := gs) i))) _
    · have := hF (ih (d I))
      rw [Subring.mem_comap, frobenius_def] at this
      exact this

end FiberCoefficientSubstitution

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCoefficientSubstitution Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.PBasisDegree.PDegree in
theorem pBasisOfFrobeniusPowSubfield (p : ℕ) [Fact p.Prime] : PBasisOfFrobeniusPowSubfield.{u} p := by
  intro K _ _ kap e E0 E1 hE s N hs hfg kst hkst s0 ss hs0 hss
  classical
  have : CharP kap p := (RingHom.charP_iff_charP kap.subtype p).2 inferInstance
  have : CharP kst p := (RingHom.charP_iff_charP kst.subtype p).2 inferInstance
  have hq : ∀ c ∈ kap, c ^ p ^ N ∈ kst := fun c hc => by
    rw [hkst]; exact Subfield.subset_closure (Or.inl ⟨⟨c, hc⟩, rfl⟩)
  have hle : kst ≤ kap := by
    rw [hkst, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.pow_mem _ c.2 _
    · exact (s _).2
  let u : Fin E0 ⊕ Fin E1 → kst := Sum.elim s0 ss
  let W : Subfield K := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pMonomialSubfield p u).map kst.subtype
  have hW : ∀ y : kst, y ∈ Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pMonomialSubfield p u → (y : K) ∈ W := fun y hy => ⟨y, hy, rfl⟩
  have hWu : ∀ m, ((u m : kst) : K) ∈ W := fun m => hW _ (by
    show u m ∈ Submodule.span _ _
    rw [← pMonomial_singleExponent p u m]; exact Submodule.subset_span ⟨_, rfl⟩)
  have hWp : ∀ y : kst, (y : K) ^ p ∈ W := fun y => by
    have := hW (y ^ p) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.mem_span_pMonomial_of_mem_frobeniusFieldRange p u (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pow_mem_frobeniusFieldRange p y))
    simpa using this
  have hsq : ∀ i : Fin e, (s i : K) ^ p ^ N ∈ W := by
    intro i
    by_cases h : (i : ℕ) < E0
    · have e1 : i = Fin.cast hE (Fin.castAdd E1 ⟨i, h⟩) := Fin.ext rfl
      rw [e1, ← hs0]
      exact W.pow_mem (hWu (Sum.inl _)) _
    · have e1 : i = Fin.cast hE (Fin.natAdd E0 ⟨(i : ℕ) - E0, by have := i.2; omega⟩) := by
        ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
      rw [e1, ← hss]
      exact hWu (Sum.inr _)
  have hkW : kst ≤ W := by
    rw [hkst, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨d, hd, -⟩ := hs c
      have hdK : (c : K) = ∑ I, (∏ i, (s i : K) ^ (I i : ℕ)) * (d I : K) ^ p := by
        have := congrArg Subtype.val hd
        rw [this]; push_cast; rfl
      show (c : K) ^ p ^ N ∈ W
      rw [hdK, sum_pow_char_pow]
      refine W.sum_mem fun I _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm p, pow_mul]
      refine W.mul_mem ?_ (hWp ⟨_, hq _ (d I).2⟩)
      rw [← Finset.prod_pow]
      refine W.prod_mem fun i _ => ?_
      rw [← pow_mul, mul_comm, pow_mul]
      exact W.pow_mem (hsq i) _
    · show (s (Fin.cast hE (Fin.castAdd E1 i)) : K) ∈ W
      rw [← hs0]; exact hWu (Sum.inl i)
  have hspan : ∀ x : kst, x ∈ Submodule.span (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFieldRange p kst) (Set.range (pMonomial p u)) := by
    intro x
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.1 (hkW x.2)
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy
  have hfin : Module.Finite (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFieldRange p kst) kst := ⟨⟨Finset.univ.image (pMonomial p u), by
    rw [eq_top_iff]; intro x _
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan x⟩⟩
  obtain ⟨f, ts, hts⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.exists_hasPDegree_of_moduleFinite p hfin
  have hfe : f = e := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IndicatorExponent.card_isPBasis_eq_of_pow_mem_of_le p kst kap hle N hq s hs ts hts
  have hrank : Module.finrank (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFieldRange p kst) kst = p ^ e := by
    rw [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hts, Fintype.card_fin, hfe]
  have hcard : Fintype.card (Fin E0 ⊕ Fin E1 → Fin p) = Module.finrank (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFieldRange p kst) kst := by
    rw [hrank, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hE]
  have hli : LinearIndependent (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFieldRange p kst) (pMonomial p u) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => hspan x) hcard
  have hind : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p u := by
    intro a ha I
    have h0 := Fintype.linearIndependent_iff.1 hli
      (fun J => ⟨a J ^ p, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pow_mem_frobeniusFieldRange p _⟩) (by
        rw [← ha]; refine Finset.sum_congr rfl fun J _ => ?_
        rw [Subfield.smul_def, smul_eq_mul, mul_comm]) I
    have : a I ^ p = 0 := congrArg Subtype.val h0
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 this
  refine ⟨Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPBasis_of_forall_eq_sum_of_isPIndependent p (fun x => (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.mem_span_pMonomial_iff_exists_sum p x).1 (hspan x))
    hind, ?_⟩
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S ∪ Finset.univ.image (fun i => (s i : K)), ?_⟩
  rw [eq_top_iff, ← hS, Subfield.closure_le]
  rintro x (hx | hx)
  · have hc := mem_subringClosure_pow_union_pBasis p s hs N ⟨x, hx⟩
    have hle2 : Subring.closure (Set.range (fun y : kap => y ^ p ^ N) ∪ Set.range s) ≤
        (Subfield.closure ((kst : Set K) ∪ ((S ∪ Finset.univ.image (fun i => (s i : K)) : Finset K) : Set K))).toSubring.comap
          kap.subtype := by
      rw [Subring.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (Or.inl (hq _ y.2))
      · exact Subfield.subset_closure (Or.inr (by simp))
    exact hle2 hc
  · exact Subfield.subset_closure (Or.inr (by simp [hx]))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
