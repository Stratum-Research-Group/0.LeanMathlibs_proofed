import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullFrameHypotheses
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBounds.ChainMovesConstants
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.NormalizedTube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PullbackIdeal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {k}
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

private theorem near_mono {F : TorusVarietyWithBoundary k K j} {P Q : SeminormPoint k K → Prop} {w : SeminormPoint k K} (h : ∀ w', P w' → Q w')
    (hP : IsEventuallyOnNormalizedTube F P w) : IsEventuallyOnNormalizedTube F Q w := by
  obtain ⟨N, hN, hw, hP⟩ := hP
  exact ⟨N, hN, hw, fun w' hw' => h w' (hP w' hw')⟩

private theorem near_and {F : TorusVarietyWithBoundary k K j} {P Q : SeminormPoint k K → Prop} {w : SeminormPoint k K} (hP : IsEventuallyOnNormalizedTube F P w)
    (hQ : IsEventuallyOnNormalizedTube F Q w) : IsEventuallyOnNormalizedTube F (fun w' => P w' ∧ Q w') w := by
  obtain ⟨N, hN, hw, hP⟩ := hP
  obtain ⟨N', hN', hw', hQ⟩ := hQ
  exact ⟨N ∩ N', @IsOpen.inter _ F.normTopology _ _ hN hN', ⟨hw, hw'⟩,
    fun w' h' => ⟨hP w' ⟨h'.1.1, h'.2⟩, hQ w' ⟨h'.1.2, h'.2⟩⟩⟩

private theorem apply_of_near_of_mem_normalizedTube {F : TorusVarietyWithBoundary k K j} {P : SeminormPoint k K → Prop} {w : SeminormPoint k K} (hw : w ∈ F.normalizedTube) (hP : IsEventuallyOnNormalizedTube F P w) :
    P w := by
  obtain ⟨N, -, hwN, hP⟩ := hP
  exact hP w ⟨hwN, hw⟩

private theorem mem_closure_of_mem (R : Subalgebra k K) (I : Set K) {f : K} (hf : f ∈ I) : f ∈ integralClosureIdeal R I := by
  refine ⟨1, fun n => if n = 1 then -f else 0, one_pos, fun n => ?_, by simp⟩
  by_cases h : n = 1
  · subst h
    simp only [if_true, pow_one]
    exact Submodule.neg_mem _ (Submodule.subset_span hf)
  · simp only [h, if_false]
    exact Submodule.zero_mem _

private theorem stable_of_strictStable {V : BirationalSpace k K} (m : PresentationFamily V) (W : BirationalSpace k K) (J : IdealSheaf k K)
    (h : m.StrictlyStabilizesIdeal W J) : m.StabilizesIdeal W J :=
  fun R hR p hp f hf d => mem_closure_of_mem R (J R) (h R hR p hp f hf d)

end

section
variable {k}

set_option maxHeartbeats 1600000 in
private theorem relativeEquivalenceWithUnitIdeal_of_extendsModelFromRegionOn (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hPS : PrincipalSliceForAll k) (hAl : ExistsNullCubeLocalizationWithTube k) (hNF : NullFamilyOfCover k)
    (hJJ : PowUniformizerLeJacobianIdeal k) (hNS : UnitIdealDominatesOnNullFrame k) (hNB : NearOnWallExtendsToBand k) (hNE : StableIdealExtendsToCube k)
    {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (A : LocalizedFrame k) (hG : IsPBasisWithDualDerivations A.K s δ D)
    (HA : ∀ (M M₀ N₁ : ℕ) (C : LocalizedFrame k) (i : A.K →ₐ[k] C.K) (lam : C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c'' : PresentationChain F' F'.X)
      (hpp : BoundaryIdealPrincipal F'), IsNullFrameOver k s δ D A M M₀ N₁ C i lam F' c'' →
      ∀ cval : ℝ, Irrational (Real.log cval) → -(N₁ : ℝ) < Real.log cval → Real.log cval < -(2 * M₀ + M : ℝ) →
        ExtendsModelFromRegionOn F' c'' {w ∈ F'.normalizedTube | Real.log (idealNorm F'.X (principalIdeal lam) w) -
          Real.log (idealNorm F'.X (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) w) = Real.log cval}) :
    RelativeEquivalenceWithUnitIdeal k A := by
  intro J a b x' x hJ ha hb hx' hxx hyp
  have hpow : ∀ (n : ℕ) (R : Subalgebra k A.K), R ∈ A.space → powIdeal A.boundaryIdeal n R = powIdeal A.F.π n R := by
    intro n R hR
    have h := L.idls.pull_self A.F.var A.F.idl hR
    exact congrArg (fun S => ((Submodule.span R S ^ n : Submodule R A.K) : Set A.K)) h
  obtain ⟨M₀, hM₀⟩ := hJJ A.K e s δ D hG A.F
  have hjj : ∀ R ∈ A.space, powIdeal A.boundaryIdeal M₀ R ⊆ jacobianIdeal δ D R := fun R hR => (hpow M₀ R hR).symm ▸ hM₀ R hR
  obtain ⟨mJ, hmJ⟩ := L.localResolutionHypotheses.pp A.K A.j A.F J hJ.1
  obtain ⟨ma, hma⟩ := L.localResolutionHypotheses.pp A.K A.j A.F a ha.1
  obtain ⟨mb, hmb⟩ := L.localResolutionHypotheses.pp A.K A.j A.F b hb.1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = M₀ + mJ + ma + mb + 3 := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁d⟩ : ∃ N₁ : ℕ, N₁ = 2 * M₀ + M + 2 := ⟨_, rfl⟩
  have hbig : M₀ + 2 ≤ M := by omega
  have hN₁ : 0 < N₁ := by omega
  have hpowX : ∀ (X : IdealSheaf k A.K) (mX : ℕ), (∀ M ≥ mX, ∀ R ∈ A.F.X, powIdeal A.F.π M R ⊆ X R) →
      mX ≤ M - 1 → ∀ R ∈ A.space, powIdeal A.boundaryIdeal (M - 1) R ⊆ X R :=
    fun X mX h hle R hR => (hpow _ R hR).symm ▸ h _ hle R hR
  obtain ⟨C, i, lam, sl, F', c', hcube, hsl, hloc, hpp, hX, hpr, hcov, htube, hlb⟩ :=
    hAl e s δ A D M M₀ N₁ hG (CodimensionBound.chainMovesConstantsByRadius A.c) hjj hbig hN₁
  obtain ⟨c'', Nf, htor, hMl, hnull, -, -, hstr, -⟩ :=
    hNF e s δ A D M M₀ N₁ C i lam sl F' c' hpp hG (CodimensionBound.chainMovesConstantsByRadius A.c) hjj hbig hN₁ hcube hsl hloc hX hpr hcov
  have hNE' : IsNullFrameOver k s δ D A M M₀ N₁ C i lam F' c'' :=
    ⟨hG, hjj, hbig, hN₁, hcube, ⟨sl, c', Nf, hsl, hloc, hX, hpr, htor, hMl,
      fun l => ⟨(hnull l).1, (Nf.chart l).2.2.1⟩⟩⟩
  have hNP : NullFrameHypotheses k s δ D A M M₀ N₁ C i lam sl F' c' c'' := ⟨hNE', hsl, hloc, htube, hlb⟩
  have hcf := Fm.cubeProperties A C i Unit (fun _ => lam) (fun _ => N₁) hcube
  have hlf := Fm.localizationProperties C sl F' c' hloc
  have hst : ∀ X : IdealSheaf k A.K, A.IsStable X → (∀ R ∈ A.space, powIdeal A.boundaryIdeal (M - 1) R ⊆ X R) →
      c''.IsStableIdeal F'.X (pullback C.space (pullbackIdeal i A.space X)) := by
    intro X hX hXp
    have hC : C.IsStable (pullbackIdeal i A.space X) := hcf.2.2.2.1 X hX
    have q := hlf.2.2.2.2.2.1 _ hC.1
    refine ⟨q.1, fun m hm => ?_⟩
    rw [hMl] at hm
    rcases List.mem_append.1 hm with h | h
    · exact (q.2.1 hC).2 m h
    · rw [List.mem_singleton] at h
      rw [h]
      exact stable_of_strictStable _ _ _ (hstr X hX hXp)
  have hstJ := hst J hJ (hpowX J mJ hmJ (by omega))
  have hsta := hst a ha (hpowX a ma hma (by omega))
  have hstb := hst b hb (hpowX b mb hmb (by omega))
  have hLeq : F'.normalizedTube = C.F.normalizedTube ∩ F'.tube F'.X := hlf.2.2.1
  have hLC : ∀ u ∈ F'.normalizedTube, u ∈ C.F.normalizedTube := by
    intro u hu
    rw [hLeq] at hu
    exact hu.1
  have hres : ∀ u ∈ C.F.normalizedTube, ∃ w ∈ A.F.normalizedTube, IsRestriction i u w := by
    intro u hu
    obtain ⟨w, hw, hr, hπ, -⟩ := hcf.2.2.2.2.2.2.1 u hu.1
    exact ⟨w, ⟨hw, hπ.symm.trans hu.2⟩, hr⟩
  have hnmF : ∀ X : IdealSheaf k A.K, A.IsStable X → ∀ u ∈ F'.normalizedTube, ∀ w, IsRestriction i u w →
      idealNorm F'.X (pullback C.space (pullbackIdeal i A.space X)) u = A.idealNorm X w := by
    intro X hX u hu w hr
    have hC : C.IsStable (pullbackIdeal i A.space X) := hcf.2.2.2.1 X hX
    obtain ⟨w', -, hr', -, hn', -⟩ := hcf.2.2.2.2.2.2.1 u (hLC u hu).1
    rw [((hlf.2.2.2.2.2.1 _ hC.1).2.2 u hu.1).1, hn' X hX.1.1, PullbackIdeals.eq_of_isRestriction hr' hr]
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs3 : Real.sqrt 2 < 2 := by nlinarith
  obtain ⟨lc, hlc⟩ : ∃ lc : ℝ, lc = (((1 : ℚ) - ((2 * M₀ + M : ℕ) : ℚ) : ℚ) : ℝ) - Real.sqrt 2 := ⟨_, rfl⟩
  have hirr : Irrational lc := hlc ▸ Irrational.ratCast_sub (q := (1 : ℚ) - ((2 * M₀ + M : ℕ) : ℚ)) irrational_sqrt_two
  have hlc' : lc = 1 - (2 * (M₀ : ℝ) + M) - Real.sqrt 2 := by rw [hlc]; push_cast; ring
  have hlo : -(N₁ : ℝ) < Real.log (Real.exp lc) := by
    rw [Real.log_exp, hlc', hN₁d]; push_cast; linarith
  have hhi : Real.log (Real.exp lc) < -(2 * M₀ + M : ℝ) := by rw [Real.log_exp, hlc']; linarith
  have hE := HA M M₀ N₁ C i lam F' c'' hpp hNE' (Real.exp lc) (by rw [Real.log_exp]; exact hirr) hlo hhi
  have hypE : ∀ u ∈ {w ∈ F'.normalizedTube | Real.log (idealNorm F'.X (principalIdeal lam) w) -
      Real.log (idealNorm F'.X (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) w) = Real.log (Real.exp lc)},
      idealNorm F'.X (pullback C.space (pullbackIdeal i A.space a)) u ≤ x * idealNorm F'.X (pullback C.space (pullbackIdeal i A.space b)) u →
      IsEventuallyOnNormalizedTube F' (fun u' => ModelControlsIdealAt F' (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) (pullback C.space (pullbackIdeal i A.space J)) u' ∧
        ModelControlsIdealAt F' (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) (pullback C.space (pullbackIdeal i A.space a)) u' ∧
        ModelControlsIdealAt F' (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) (pullback C.space (pullbackIdeal i A.space b)) u') u := by
    intro u hu hle
    obtain ⟨w, hwL, hr⟩ := hres u (hLC u hu.1)
    have hle' : A.idealNorm a w ≤ x * A.idealNorm b w := by
      rwa [hnmF a ha u hu.1 w hr, hnmF b hb u hu.1 w hr] at hle
    have hN := hyp w hwL hle'
    exact near_and (hNS s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP J hJ u hu.1 w hr (near_mono (fun _ h => h.1) hN))
      (near_and (hNS s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP a ha u hu.1 w hr (near_mono (fun _ h => h.2.1) hN))
        (hNS s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP b hb u hu.1 w hr (near_mono (fun _ h => h.2.2) hN)))
  obtain ⟨I', hI', hIsee, hIeqv⟩ := hE (pullback C.space (pullbackIdeal i A.space J)) (pullback C.space (pullbackIdeal i A.space a))
    (pullback C.space (pullbackIdeal i A.space b)) (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) ((x' + x) / 2) x hstJ hsta hstb
    (Cc.see.st ⟨C.K, C.j, F', c'', hpp⟩).1 (by linarith) (by linarith) hypE
  obtain ⟨ε₁, hε₁, hb1⟩ := hNB s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP (Real.exp lc) hlo hhi
    (pullback C.space (pullbackIdeal i A.space J)) (pullback C.space (pullbackIdeal i A.space J)) 1 2 (ModelControlsIdealAt F' I' (pullback C.space (pullbackIdeal i A.space J))) hstJ hstJ
    (by norm_num) (fun u hu _ => hIsee u hu)
  obtain ⟨ε₂, hε₂, hb2⟩ := hNB s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP (Real.exp lc) hlo hhi
    (pullback C.space (pullbackIdeal i A.space a)) (pullback C.space (pullbackIdeal i A.space b)) ((3 * x' + x) / 4) ((x' + x) / 2)
    (SeeEachOther F' I' (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k))) hsta hstb (by linarith) hIeqv
  obtain ⟨Ξ, hΞ, hΞs⟩ := hNE s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP I' hI'
  have hεpos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨q₂, hq₂⟩ := exists_nat_gt (1 / min ε₁ ε₂)
  have hq₂r : (0 : ℝ) < q₂ := lt_trans (by positivity) hq₂
  have hq₂pos : 0 < q₂ := by exact_mod_cast hq₂r
  have hq₂1 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂pos
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast (show 3 ≤ M by omega)
  have hM0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
  have hlcneg : lc ≤ -1 := by rw [hlc']; linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -lc * q₂ := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hq₁le : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hq₁lt : y < ((⌊y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
  have hq₁pos : 0 < ⌊y⌋₊ := Nat.floor_pos.2 hy1
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℕ, q₁ = ⌊y⌋₊ := ⟨_, rfl⟩
  rw [← hq₁] at hq₁le hq₁lt hq₁pos
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -(q₁ : ℝ) / q₂ := ⟨_, rfl⟩
  have htd : t - lc = (y - q₁) / q₂ := by rw [ht, hy]; field_simp; ring
  have ht0 : t ≤ 0 := by rw [ht]; exact div_nonpos_of_nonpos_of_nonneg (by simp) hq₂r.le
  have htl : lc ≤ t := by
    have : 0 ≤ (y - q₁) / q₂ := div_nonneg (by linarith) hq₂r.le
    linarith
  have htε : t - lc ≤ min ε₁ ε₂ := by
    rw [htd]
    have h1 : (y - q₁) / q₂ ≤ 1 / q₂ := div_le_div_of_nonneg_right (by linarith) hq₂r.le
    have h2 : 1 / (q₂ : ℝ) < min ε₁ ε₂ := (one_div_lt hεpos hq₂r).1 hq₂
    linarith
  have hband : ∀ u : C.Point, Real.log (u.v lam) = t →
      |Real.log (u.v lam) - Real.log (Real.exp lc)| ≤ ε₁ ∧ |Real.log (u.v lam) - Real.log (Real.exp lc)| ≤ ε₂ := by
    intro u hu
    rw [hu, Real.log_exp, abs_of_nonneg (by linarith)]
    exact ⟨htε.trans (min_le_left _ _), htε.trans (min_le_right _ _)⟩
  have hone : A.IsStable A.oneIdeal := (Cc.see.st A).1
  have hπst : A.IsStable A.F.π := (Cc.see.st A).2.1
  have hπq : A.IsStable (powIdeal A.F.π q₁) := (((Cc.see.st A).2.2 A.F.π A.F.π hπst hπst).2.2 q₁)
  have htw : ∀ w ∈ A.F.normalizedTube, (A.logIdealNorm (powIdeal A.F.π q₁) w - A.logIdealNorm A.oneIdeal w) / (q₂ : ℝ) = t := by
    intro w hw
    have h1 : A.idealNorm (powIdeal A.F.π q₁) w = A.idealNorm A.F.π w ^ q₁ := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.idealNorm_powIdeal L A.F.idl hw.1 q₁
    have h2 : A.idealNorm A.oneIdeal w = 1 := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.idealNorm_oneIdeal L hw.1 hone.1.1
    have h3 : A.idealNorm A.F.π w = Real.exp (-1) := hw.2
    show (Real.log (A.idealNorm (powIdeal A.F.π q₁) w) - Real.log (A.idealNorm A.oneIdeal w)) / (q₂ : ℝ) = t
    rw [h1, h2, h3, ← Real.exp_nat_mul, Real.log_exp, Real.log_one, ht]
    ring
  obtain ⟨r, hr, hrw⟩ := hPS A C i Unit (fun _ => lam) (fun _ => N₁) hcube (powIdeal A.F.π q₁) A.oneIdeal J A.oneIdeal A.oneIdeal q₂ Ξ
    hπq hone hJ hone hone hq₂pos hΞ
  have hOvS : ∀ w ∈ A.F.normalizedTube, ∀ u : C.Point, (u ∈ C.F.normalizedTube ∧ IsRestriction i u w ∧ Real.log (u.v lam) = t) →
      C.IsDominatedAt Ξ (pullbackIdeal i A.space (powIdeal A.F.π q₁)) u ∧ C.IsDominatedAt Ξ (pullbackIdeal i A.space A.oneIdeal) u ∧ C.IsDominatedAt Ξ (pullbackIdeal i A.space J) u := by
    intro w hw u hu
    have hB := hb1 u hu.1 (hband u hu.2.2).1
    have hP := hB.2 (le_of_eq (one_mul _).symm)
    have h3 := (hΞs u hB.1 w hu.2.1).1 J hJ hP
    exact ⟨h3.2.2 q₁, h3.2.1, h3.1⟩
  have hOvE : ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ (3 * x' + x) / 4 * A.idealNorm b w → IsLogRegularAtCenter A.F A.oneIdeal w →
      ∀ u : C.Point, (u ∈ C.F.normalizedTube ∧ IsRestriction i u w ∧ Real.log (u.v lam) = t) → C.IsEquivalentAt Ξ (pullbackIdeal i A.space A.oneIdeal) u := by
    intro w hw hle hgd u hu
    have hB := hb2 u hu.1 (hband u hu.2.2).2
    have hle' : idealNorm F'.X (pullback C.space (pullbackIdeal i A.space a)) u ≤ (3 * x' + x) / 4 * idealNorm F'.X (pullback C.space (pullbackIdeal i A.space b)) u := by
      rw [hnmF a ha u hB.1 w hu.2.1, hnmF b hb u hB.1 w hu.2.1]
      exact hle
    exact (hΞs u hB.1 w hu.2.1).2 hgd (hB.2 hle')
  have hlowt : -(N₁ : ℝ) ≤ t := by
    have := hlo
    rw [Real.log_exp] at this
    linarith
  have hslice : ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt r J w ∧ (A.IsDominatedAt A.oneIdeal (powIdeal A.F.π q₁) w → A.IsDominatedAt A.oneIdeal A.oneIdeal w →
      (∀ u : C.Point, (u ∈ C.F.normalizedTube ∧ IsRestriction i u w ∧ Real.log (u.v lam) = t) → C.IsEquivalentAt Ξ (pullbackIdeal i A.space A.oneIdeal) u) →
      A.IsEquivalentAt r A.oneIdeal w) := by
    intro w hw
    have h := hrw w hw
    dsimp only at h
    rw [htw w hw] at h
    have h' := h hlowt ht0 (hOvS w hw)
    exact ⟨h'.1, fun h1 h2 h3 => h'.2 A.oneIdeal (Or.inl rfl) h1 h2 h3⟩
  have hEq : ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ (3 * x' + x) / 4 * A.idealNorm b w → A.IsEquivalentAt r A.oneIdeal w := by
    intro w hw hle
    have hbpos := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.idealNorm_pos L hb.1 hw.1
    have hle2 : A.idealNorm a w ≤ x * A.idealNorm b w := hle.trans (by nlinarith)
    have hP := apply_of_near_of_mem_normalizedTube hw (hyp w hw hle2)
    have hgd : IsLogRegularAtCenter A.F A.oneIdeal w := (Cc.see.ops A A.oneIdeal J J hone.1 hJ.1 hJ.1 w hw.1).2.2.2.2.1 hP.1
    have hops := Cc.see.ops A A.oneIdeal A.F.π A.F.π hone.1 hπst.1 hπst.1 w hw.1
    have hsπ : A.IsDominatedAt A.oneIdeal (powIdeal A.F.π q₁) w := (hops.2.2.1 q₁ hq₁pos).2 (hops.2.2.2.2.2 hgd).2
    have hs1 : A.IsDominatedAt A.oneIdeal A.oneIdeal w := hops.2.2.2.1.2 hgd
    exact (hslice w hw).2 hsπ hs1 (hOvE w hw hle hgd)
  refine ⟨r, hr, fun w hw => (hslice w hw).1, fun w hw hle => ?_⟩
  have hbpos := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.idealNorm_pos L hb.1 hw.1
  have hU : IsOpen {u : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.NormalizedTube A | A.idealNorm a u.1 < (3 * x' + x) / 4 * A.idealNorm b u.1} :=
    isOpen_lt (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.continuous_idealNorm a (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal ha.1))
      (continuous_const.mul (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.continuous_idealNorm b (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal hb.1)))
  refine (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing.near_iff_mem_interior (A.IsEquivalentAt r A.oneIdeal) ⟨w, hw⟩).2 (interior_maximal (fun u hu => ?_) hU ?_)
  · exact hEq u.1 u.2 (le_of_lt hu)
  · show A.idealNorm a w < (3 * x' + x) / 4 * A.idealNorm b w
    nlinarith

end

theorem relativeEquivalenceOfWalls_of_relativeEquivalenceOfLocalizations (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hPS : PrincipalSliceForAll k) (hAl : ExistsNullCubeLocalizationWithTube k) (hNF : NullFamilyOfCover k)
    (hJJ : PowUniformizerLeJacobianIdeal k) (hRL : RelativeEquivalenceOfLocalizations k) (hNS : UnitIdealDominatesOnNullFrame k) (hNB : NearOnWallExtendsToBand k) (hNE : StableIdealExtendsToCube k) : RelativeEquivalenceOfWalls k := by
  intro e s δ D B hG H
  exact hRL B fun J₀ F₀ c₀ pp₀ hl =>
    relativeEquivalenceWithUnitIdeal_of_extendsModelFromRegionOn L Fm Cc hPS hAl hNF hJJ hNS hNB hNE s δ D ⟨B.K, B.j, F₀, c₀, pp₀⟩ hG (H J₀ F₀ c₀ pp₀ hl)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
