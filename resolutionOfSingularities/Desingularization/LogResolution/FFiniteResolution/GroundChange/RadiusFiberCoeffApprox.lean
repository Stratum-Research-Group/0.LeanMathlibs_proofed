import Desingularization.LogResolution.FFiniteResolution.GroundChange.BlockNormConjugation
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ApproxSubgroundHom
open scoped NNReal
open MvPowerSeries
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsRadiusFiberCoeffApproxOfCardLt : Prop :=
  CharP k p → ∀ (K P₀ : Type u) [Field K] [Algebra k K] [NormedField P₀] [IsUltrametricDist P₀] [Algebra k P₀]
    (v : Valuation K ℝ≥0) (G : Ground p K v) (ι₀ : K →ₐ[k] P₀) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S₀ : TangentModelData p ι₀ t j), (∀ g, ‖ι₀ g‖ = v g) → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι₀) → GroundFrame p G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P₀ → FiberSeriesNearConstant S₀ s e' →
    ∃ ρ₁ : ℝ, ρ₁ < 1 ∧ ∀ m : Fin n, max j s ≤ (m : ℕ) → (m : ℕ) < s + e' →
      Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (fiberCoeff hj (S₀.Φ ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩) 0) ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩ - baseToAll hj (fiberCoeff hj (S₀.Φ ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩) 0)) ≤ ρ₁

end

namespace FiberCoefficientBounds
open Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

private lemma hasBoundedCoeffs_pow_and_supNorm_pow_le {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E] {f : MvPowerSeries σ E}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (N : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f ^ N) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ N) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ N := by
  induction N with
  | zero => simp only [pow_zero]; exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, le_of_eq Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one⟩
  | succ N ih =>
    refine ⟨by rw [pow_succ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ih.1 hf, ?_⟩
    rw [pow_succ, pow_succ]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le ih.1 hf).trans
      (mul_le_mul_of_nonneg_right ih.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))

private lemma extendByZero_of_lt {K : Type u} [Field K] {n : ℕ} (t : Fin n → K) {m : ℕ} (h : m < n) : extendByZero t m = t ⟨m, h⟩ := dif_pos h

private lemma baseToAll_pow {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (N : ℕ) :
    baseToAll hj (f ^ N) = baseToAll hj f ^ N := by
  rw [← baseInclusionAlgHom_apply, map_pow, baseInclusionAlgHom_apply]

end FiberCoefficientBounds

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCoefficientSubstitution Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCoefficientBounds Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap in
theorem existsApproxSubgroundHom_of_pBasis_of_radius_of_taylor (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [hchk : CharP k p] (hPB : PBasisOfFrobeniusPowSubfield.{u} p)
    (hC1 : ExistsRadiusFiberCoeffApproxOfCardLt k p) (hTay : ExistsTaylorGroundHom k p) : ExistsApproxSubgroundHomOfCardLt k p := by
  intro K P₀ _ _ _ _ _ v G ι₀ n t s e' j hj S₀ κ w₀ β₀ hv hsm hF hs hP hJ hH3 hSt
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P₀ p := charP_of_injective_algebraMap (algebraMap k P₀).injective p
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) p :=
    charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin n) (R := P₀)) p
  obtain ⟨e0f, d0, r, he, hsd, hn, hGs, -⟩ := hF.lay
  obtain ⟨ρ₁, hρ₁, hC⟩ := hC1 hchk K P₀ v G ι₀ n t s e' j hj S₀ hv hsm hF hs hP hH3
  obtain ⟨e, c, hc1, hq⟩ := hSt.quot.2.2.2
  set a' := S₀.a + e with ha'
  set E0 := e0f + min e' (j - s) with hE0
  set E1 := e' - min e' (j - s) with hE1
  have hE : E0 + E1 = G.e := by omega
  set ρ := max (max (max ρ₁ 0 ^ p ^ e) c) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := by
    refine max_lt (max_lt ?_ hc1) one_pos
    exact pow_lt_one₀ (le_max_right _ _) (max_lt hρ₁ one_pos) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hidx0 : ∀ i : Fin E0, ∃ m' : Fin j, (G.s (Fin.cast hE (Fin.castAdd E1 i)) : K) = t (Fin.castLE hj m') := by
    intro i
    have hg := hGs (Fin.cast hE (Fin.castAdd E1 i))
    simp only [Fin.val_cast, Fin.val_castAdd] at hg
    by_cases hi : (i : ℕ) < e0f
    · rw [if_pos hi] at hg
      refine ⟨⟨i, by omega⟩, hg.trans (extendByZero_of_lt t (by omega))⟩
    · rw [if_neg hi] at hg
      refine ⟨⟨s + ((i : ℕ) - e0f), by omega⟩, hg.trans (extendByZero_of_lt t (by omega))⟩
  choose m0 hm0 using hidx0
  have hmin : ∀ b : Fin E1, min e' (j - s) = j - s := fun b => by have := b.2; omega
  have hidx1 : ∀ b : Fin E1, (G.s (Fin.cast hE (Fin.natAdd E0 b)) : K) = t ⟨j + b, by have := b.2; omega⟩ := by
    intro b
    have hg := hGs (Fin.cast hE (Fin.natAdd E0 b))
    simp only [Fin.val_cast, Fin.val_natAdd] at hg
    rw [if_neg (by omega)] at hg
    refine hg.trans ?_
    have := hmin b
    rw [show s + (E0 + (b : ℕ) - e0f) = j + b by omega]
    exact extendByZero_of_lt t _
  set kst : Subfield K := Subfield.closure ((Set.range fun c : G.kap => (c : K) ^ p ^ a') ∪
    Set.range fun i : Fin E0 => (G.s (Fin.cast hE (Fin.castAdd E1 i)) : K)) with hkst
  let s0 : Fin E0 → kst := fun i => ⟨_, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩
  let ss : Fin E1 → kst := fun b =>
    ⟨_, Subfield.subset_closure (Or.inl ⟨G.s (Fin.cast hE (Fin.natAdd E0 b)), rfl⟩)⟩
  have hle : ∀ c ∈ kst, c ∈ S₀.M := by
    intro c hc
    have hsub : ((Set.range fun c : G.kap => (c : K) ^ p ^ a') ∪
        Set.range fun i : Fin E0 => (G.s (Fin.cast hE (Fin.castAdd E1 i)) : K)) ⊆ S₀.M.toSubfield := by
      rintro x (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · show (c : K) ^ p ^ a' ∈ S₀.M
        have := S₀.pow_mem ((c : K) ^ p ^ e)
        rwa [← pow_mul, ← pow_add, add_comm e] at this
      · show (G.s (Fin.cast hE (Fin.castAdd E1 i)) : K) ∈ S₀.M
        rw [hm0 i]; exact S₀.base_mem ⟨Fin.castLE hj (m0 i), (m0 i).2⟩
    exact (Subfield.closure_le.mpr hsub) hc
  have hkap : kst ≤ G.kap := by
    apply Subfield.closure_le.mpr
    rintro x (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.pow_mem _ c.2 _
    · exact (G.s _).2
  have htriv : ∀ c : kst, (c : K) ≠ 0 → ‖ι₀ c‖ = 1 := by
    intro c hc
    rw [hv, G.triv _ (hkap c.2) hc]; rfl
  obtain ⟨hpb, hfin⟩ := hPB K G.kap G.e E0 E1 hE G.s a' G.pb G.fg kst rfl s0 ss (fun _ => rfl) (fun _ => rfl)
  let σ0 : Fin E0 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀ := fun i => β₀ (m0 i)
  have hσ0 : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ0 i) ∧ S₀.Φ ⟨(s0 i : K), hle _ (s0 i).2⟩ = baseToAll hj (subst w₀ (σ0 i)) := by
    intro i
    refine ⟨(hSt.fac (m0 i)).1, ?_⟩
    rw [← (hSt.fac (m0 i)).2]
    have e1 : (⟨(s0 i : K), hle _ (s0 i).2⟩ : S₀.M) =
        ⟨t (Fin.castLE hj (m0 i)), S₀.base_mem ⟨Fin.castLE hj (m0 i), (m0 i).2⟩⟩ := Subtype.ext (hm0 i)
    rw [e1]
    exact (baseToAll_fiberCoeff_zero_of_varsSubset hj (S₀.base ⟨Fin.castLE hj (m0 i), (m0 i).2⟩)).symm
  have hsg : ∀ b : Fin E1, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨(ss b : K), hle _ (ss b).2⟩ - baseToAll hj (subst w₀ g)) ≤ ρ := by
    intro b
    have hmb := hmin b
    set m : Fin n := ⟨j + b, by have := b.2; omega⟩ with hm
    have hr := hC m (by simp only [hm]; omega) (by simp only [hm]; have := b.2; omega)
    set F := S₀.Φ ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩ with hFdef
    set f := fiberCoeff hj F 0 with hf
    obtain ⟨g, hgi, hgb⟩ := hq f hr.1
    refine ⟨g, hgi, ?_⟩
    have hss : (⟨(ss b : K), hle _ (ss b).2⟩ : S₀.M) = ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩ ^ p ^ e := by
      apply Subtype.ext
      show (G.s (Fin.cast hE (Fin.natAdd E0 b)) : K) ^ p ^ a' = (t m ^ p ^ S₀.a) ^ p ^ e
      rw [hidx1 b, ← pow_mul, ← pow_add]
    rw [hss, map_pow]
    have hw0 : ∀ l, constantCoeff (w₀ l) = 0 := fun l => (hSt.quot.1 l).2
    have hwi : ∀ l, CoeffNormLeOne (w₀ l) := fun l => (hSt.quot.1 l).1
    have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := ⟨‖ι₀ (t m ^ p ^ S₀.a)‖, fun I => S₀.vc.contr _ I⟩
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hr.1⟩
    have hgb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hgi⟩
    have hsgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w₀ g) := (Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.hasBoundedCoeffs_subst_and_supNorm_le hwi hw0 hgb').1
    have hpow : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f ^ p ^ e) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hfb _
    have hsplit : F ^ p ^ e - baseToAll hj (subst w₀ g) =
        (F - baseToAll hj f) ^ p ^ e + baseToAll hj (f ^ p ^ e - subst w₀ g) := by
      rw [sub_pow_char_pow, baseToAll_sub, baseToAll_pow]; ring
    rw [hsplit]
    have hD : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F - baseToAll hj f) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hFb (hasBoundedCoeffs_baseToAll hj hfb)
    have h1 := hasBoundedCoeffs_pow_and_supNorm_pow_le hD (p ^ e)
    have h2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f ^ p ^ e - subst w₀ g) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hpow hsgb
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le h1.1 (hasBoundedCoeffs_baseToAll hj h2)).trans (max_le ?_ ?_)
    · refine h1.2.trans ?_
      refine (pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (hr.2.trans (le_max_left ρ₁ 0)) _).trans ?_
      exact (le_max_left _ _).trans (le_max_left _ _)
    · rw [supNorm_baseToAll hj h2]
      exact hgb.trans ((le_max_right _ _).trans (le_max_left _ _))
  choose sg0 hsg0 using hsg
  have hsgI : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sg0 b) ∧ CoeffNormLeOne (sg0 b) := fun b => ⟨⟨1, (hsg0 b).1⟩, (hsg0 b).1⟩
  obtain ⟨al0, hint, hal_s0, hal_ss, hlnk⟩ := hTay hchk K P₀ ι₀ n t j hj S₀ w₀ kst hle E0 E1 s0 ss σ0 sg0 ρ
    hP hSt.quot hSt.tow hpb htriv hρ0 hρ1 hσ0 hsgI (fun b => (hsg0 b).2)
  refine ⟨a', kst, hle, E0, E1, s0, ss, sg0, al0, ρ, hρ1, rfl, ?_, ?_, ?_, hpb, hfin, hsgI, hint, hal_ss,
    hlnk, ?_, fun b => (hsg0 b).2⟩
  · intro i
    exact ⟨Fin.cast hE (Fin.castAdd E1 i), Fin.castLE hj (m0 i), (m0 i).2, rfl, (hm0 i).symm⟩
  · omega
  · intro b
    have := hmin b
    refine ⟨⟨j + b, by have := b.2; omega⟩, by simp only; omega, ?_⟩
    show (G.s (Fin.cast hE (Fin.natAdd E0 b)) : K) ^ p ^ a' = _
    rw [hidx1 b]
  · intro i
    rw [(hσ0 i).2, hal_s0 i]

namespace FiberCoefficientBounds
open Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

private lemma fiberCoeff_one_of_ne_zero {hj : j ≤ n} {I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ} (hI : I ≠ 0) : fiberCoeff hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = 0 := by
  ext J
  rw [coeff_eq_coeff_mapDomain_add_mapDomain, coeff_one, if_neg, map_zero]
  intro h
  have h2 : Finsupp.mapDomain Subtype.val I = 0 := by
    have := congrArg (fun x => x) h
    exact (add_eq_zero.mp h).2
  exact hI (Finsupp.mapDomain_injective Subtype.val_injective (h2.trans Finsupp.mapDomain_zero.symm))

private lemma norm_coeff_fiberCoeff_le (S : TangentModelData p ι t j) (hj : j ≤ n) (h : S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ∀ J, ‖coeff J (fiberCoeff hj (S.Φ h) I)‖ ≤ ‖ι h‖ := fun J => by
  rw [coeff_eq_coeff_mapDomain_add_mapDomain]; exact S.vc.contr h _

private lemma norm_apply_eq_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · have h1 := hg x hx
    have e : g x = (g x - x) + x := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1), max_eq_right h1.le]

private lemma supNorm_fiberCoeff_le_of_supNorm_restrictToFiber_sub_le [CompleteSpace P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p ι t j) (hj : j ≤ n) (h : S.M) {ρ : ℝ}
    (hom : ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h' : S.M, g (ι h') = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h'))
    (conj : ∀ (a : Fin n → P) (g : P ≃ₐ[k] P), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → (∀ x, ‖g x‖ = ‖x‖) →
      (∀ h' : S.M, g (ι h') = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h')) → ∀ (r : ℕ) (c : Fin r → P) (hs : Fin r → S.M),
        blockNorm S hj (fun m => a (Fin.castLE hj m)) (fun s => g (c s)) hs = blockNorm S hj 0 c hs)
    (hH : Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (S.Φ h) - C (ι h)) ≤ ρ) :
    ∀ I' : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ, I' ≠ 0 → Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj (S.Φ h) I') ≤ ρ := by
  intro I' hI'
  refine Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates.supNorm_le_of_forall_norm_evalTsum_le hP ⟨_, norm_coeff_fiberCoeff_le S hj h I'⟩ fun x hx => ?_
  let z : Fin n → P := fun m => if hm : (m : ℕ) < j then x ⟨m, hm⟩ else 0
  have hz : ∀ m, ‖z m‖ < 1 := fun m => by
    simp only [z]; split_ifs
    · exact hx _
    · rw [norm_zero]; exact one_pos
  obtain ⟨g, hg, hgη⟩ := hom z hz
  have hc := conj z g hz (norm_apply_eq_of_trivialOnGraded hg) hgη 2 ![1, -(ι h)] ![h, 1]
  have hzx : (fun m : Fin j => z (Fin.castLE hj m)) = x := by
    funext m; simp only [z, Fin.val_castLE, dif_pos m.2]
  rw [hzx] at hc
  have h0 : blockNorm S hj 0 ![1, -(ι h)] ![h, 1] = Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (S.Φ h) - C (ι h)) := by
    unfold blockNorm
    congr 1
    ext I
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_smul,
      map_add, map_sub, coeff_smul, coeff_C]
    show Desingularization.NonarchimedeanAnalysis.evalTsum 0 (fiberCoeff hj (S.Φ h) I) + -(ι h) * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (fiberCoeff hj 1 I) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_eq_coeff_mapDomain_add_mapDomain, coeff_eq_coeff_mapDomain_add_mapDomain,
      Finsupp.mapDomain_zero, zero_add, coeff_one]
    show restrictToFiber (j := j) (S.Φ h) I + _ = restrictToFiber (j := j) (S.Φ h) I - _
    by_cases hI : I = 0
    · rw [if_pos (by rw [hI, Finsupp.mapDomain_zero]), if_pos hI]; ring
    · rw [if_neg, if_neg hI]
      · ring
      · intro e
        exact hI (Finsupp.mapDomain_injective Subtype.val_injective (e.trans Finsupp.mapDomain_zero.symm))
  set T : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
    ∑ s, (fun s => g (![1, -(ι h)] s)) s • restrictToFiberAt hj x (S.Φ (![h, 1] s)) with hT
  have hxle : ∀ m, ‖x m‖ ≤ 1 := fun m => (hx m).le
  have hTc : coeff I' T = Desingularization.NonarchimedeanAnalysis.evalTsum x (fiberCoeff hj (S.Φ h) I') := by
    simp only [hT, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_smul,
      map_add, coeff_smul, map_neg]
    show Desingularization.NonarchimedeanAnalysis.evalTsum x (fiberCoeff hj (S.Φ h) I') + -(g (ι h)) * Desingularization.NonarchimedeanAnalysis.evalTsum x (fiberCoeff hj 1 I') = _
    rw [fiberCoeff_one_of_ne_zero hI', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, mul_zero, add_zero]
  have hTb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs T := by
    refine ⟨‖ι h‖ + ‖g (ι h)‖, fun I => ?_⟩
    simp only [hT, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_smul,
      map_add, coeff_smul, map_neg]
    show ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (fiberCoeff hj (S.Φ h) I) + -(g (ι h)) * Desingularization.NonarchimedeanAnalysis.evalTsum x (fiberCoeff hj 1 I)‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hxle _ ⟨_, norm_coeff_fiberCoeff_le S hj h I⟩).trans
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_fiberCoeff_le S hj h I))
    · rw [norm_mul, norm_neg]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have hb1 : ∀ J, ‖coeff J (fiberCoeff hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I)‖ ≤ 1 := fun J => by
        rw [coeff_eq_coeff_mapDomain_add_mapDomain, coeff_one]; split_ifs <;> simp
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hxle _ ⟨_, hb1⟩).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hb1)
  rw [← hTc]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hTb I').trans ?_
  have : Desingularization.NonarchimedeanAnalysis.supNorm T = blockNorm S hj x (fun s => g (![1, -(ι h)] s)) ![h, 1] := rfl
  rw [this, hc, h0]; exact hH

end
end FiberCoefficientBounds

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCoefficientSubstitution Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCoefficientBounds Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap in
theorem existsRadiusFiberCoeffApprox_of_algEquiv_of_blockNormConj (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (hAlgEquivEvalSeries : ExistsAlgEquivEvalSeriesMapOfCardLt k p) (hBC : BlockNormConjInvariantOfCardLt k p) :
    ExistsRadiusFiberCoeffApproxOfCardLt k p := by
  intro hch K P₀ _ _ _ _ _ v G ι₀ n t s e' j hj S₀ hv hsm hF hs hP hH3
  have : CompleteSpace P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ, hb⟩ := hH3
  obtain ⟨e0f, d0, r, he, hsd, hn, hGs, -⟩ := hF.lay
  refine ⟨ρ, hρ, fun m hm1 hm2 => ?_⟩
  have hsb : s + ((m : ℕ) - s) < n := by omega
  have hbnd := hb ((m : ℕ) - s) hsb (by omega) (by omega)
  have htm : t ⟨s + ((m : ℕ) - s), hsb⟩ = t m := congrArg t (Fin.ext (by simp only; omega))
  have hsub : (⟨t ⟨s + ((m : ℕ) - s), hsb⟩ ^ p ^ S₀.a, S₀.pow_mem _⟩ : S₀.M) = ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩ :=
    Subtype.ext (by simp only [htm])
  rw [hsub] at hbnd
  have hbnd' : Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (S₀.Φ ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩) - C (ι₀ (t m ^ p ^ S₀.a))) ≤ ρ := by
    have e2 : ι₀ (t ⟨s + ((m : ℕ) - s), hsb⟩ ^ p ^ S₀.a) = ι₀ (t m ^ p ^ S₀.a) := by rw [htm]
    rw [e2] at hbnd; exact hbnd
  set h : S₀.M := ⟨t m ^ p ^ S₀.a, S₀.pow_mem _⟩ with hh
  have key := supNorm_fiberCoeff_le_of_supNorm_restrictToFiber_sub_le hP S₀ hj h (hAlgEquivEvalSeries hch K P₀ v G ι₀ n t s e' j hj S₀ hv hsm hF hP)
    (hBC hch K P₀ v G ι₀ n t s e' j hj S₀ hv hsm hF hP) hbnd'
  have hρ0 : 0 ≤ ρ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans hbnd'
  have hgs : (G.s ⟨e0f + ((m : ℕ) - s), by omega⟩ : K) = t m := by
    have hg := hGs ⟨e0f + ((m : ℕ) - s), by omega⟩
    simp only at hg
    rw [if_neg (by omega), show s + (e0f + ((m : ℕ) - s) - e0f) = m by omega] at hg
    rw [hg, extendByZero_of_lt t m.2]
  have hle1 : ‖ι₀ (h : K)‖ ≤ 1 := by
    show ‖ι₀ (t m ^ p ^ S₀.a)‖ ≤ 1
    rw [map_pow, norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    by_cases h0 : t m = 0
    · rw [h0, map_zero, norm_zero]; exact zero_le_one
    · rw [hv, ← hgs, G.triv _ (G.s _).2 (hgs ▸ h0)]; rfl
  refine ⟨fun J => (norm_coeff_fiberCoeff_le S₀ hj h 0 J).trans hle1, ?_⟩
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 fun I => ?_
  rw [map_sub, coeff_baseToAll]
  split_ifs with hI
  · rw [coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero, mapDomain_restrictBase hj hI, sub_self, norm_zero]; exact hρ0
  · rw [sub_zero]
    have hne : restrictFiber (j := j) I ≠ 0 := by
      intro h0
      apply hI
      have := mapDomain_restrictBase_add_mapDomain_val hj I
      rw [h0, Finsupp.mapDomain_zero, add_zero] at this
      rw [← this]; exact isSupportedBelow_mapDomain_castLE hj _
    have e : coeff I (S₀.Φ h) = coeff (restrictBase hj I) (fiberCoeff hj (S₀.Φ h) (restrictFiber (j := j) I)) := by
      rw [coeff_eq_coeff_mapDomain_add_mapDomain, mapDomain_restrictBase_add_mapDomain_val hj I]
    rw [e]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨_, norm_coeff_fiberCoeff_le S₀ hj h _⟩ _).trans (key _ hne)

theorem existsApproxSubgroundHom_of_algEquiv_of_blockNormConj (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hAlgEquivEvalSeries : ExistsAlgEquivEvalSeriesMapOfCardLt k p)
    (hBC : BlockNormConjInvariantOfCardLt k p) : ExistsApproxSubgroundHomOfCardLt k p :=
  existsApproxSubgroundHom_of_pBasis_of_radius_of_taylor k p (pBasisOfFrobeniusPowSubfield p) (existsRadiusFiberCoeffApprox_of_algEquiv_of_blockNormConj k p hAlgEquivEvalSeries hBC) (existsTaylorGroundHom k p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence

theorem existsAnchor_of_transitive_of_blockNormInvariant (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hH : Desingularization.LogResolution.AnalyticFrames.IsometriesTransitiveOnBlocksOfSeparatingBasis k p)
    (hB : Desingularization.LogResolution.DeckTransformations.BlockNormTranslationInvariant k p) : Desingularization.LogResolution.DeckTransformations.AnchorData.ExistsAnchor k p :=
  existsAnchor_of_existsApproxSubgroundHomOfCardLt k p (AnchorMovingBasis.existsApproxSubgroundHom_of_algEquiv_of_blockNormConj k p (existsAlgEquivEvalSeriesMapOfCardLt_of_isometriesTransitive k p hH) (blockNormConjInvariantOfCardLt_of_blockNormTranslationInvariant k p hB))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
