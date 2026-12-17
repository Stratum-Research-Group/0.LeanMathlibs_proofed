import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullFrameHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PullbackRationalIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.IdealNormBallSupBound
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

namespace NullBand

private theorem exists_band_of_mem_interior {X : Type*} [TopologicalSpace X] [CompactSpace X] (f g h : X → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (c x' : ℝ) (P : X → Prop)
    (hyp : ∀ u, f u = c → g u ≤ x' * h u → u ∈ interior {u | P u}) :
    ∃ η > 0, ∀ u, |f u - c| < η → g u ≤ x' * h u → P u := by
  classical
  have hSc : IsClosed ({u | g u ≤ x' * h u} \ interior {u | P u}) :=
    (isClosed_le hg (continuous_const.mul hh)).sdiff isOpen_interior
  rcases ({u | g u ≤ x' * h u} \ interior {u | P u}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun u _ hu => ?_⟩
    by_contra hP
    have hm : u ∈ ({u | g u ≤ x' * h u} \ interior {u | P u}) :=
      ⟨hu, fun hi => hP (interior_subset hi)⟩
    rw [he] at hm
    exact hm
  · obtain ⟨u₀, hu₀, hmin⟩ := hSc.isCompact.exists_isMinOn hne
      ((hf.sub continuous_const).abs.continuousOn)
    have hpos : 0 < |f u₀ - c| := by
      rcases (abs_nonneg (f u₀ - c)).lt_or_eq with h0 | h0
      · exact h0
      · exfalso
        have hfc : f u₀ = c := sub_eq_zero.1 (abs_eq_zero.1 h0.symm)
        exact hu₀.2 (hyp u₀ hfc hu₀.1)
    refine ⟨|f u₀ - c|, hpos, fun u hu hle => ?_⟩
    by_contra hP
    have huS : u ∈ ({u | g u ≤ x' * h u} \ interior {u | P u}) :=
      ⟨hle, fun hi => hP (interior_subset hi)⟩
    have h1 : |f u₀ - c| ≤ |f u - c| := hmin huS
    linarith

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

private theorem span_le_one_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) :
    Submodule.span R S ≤ (1 : Submodule R K) := by
  rw [Submodule.span_le]
  intro x hx
  exact Submodule.mem_one.2 ⟨⟨x, h hx⟩, rfl⟩

private theorem mem_of_mem_of_le_one {R : Subalgebra k K} {p : Submodule R K} (hp : p ≤ 1) {x : K}
    (hx : x ∈ p) : x ∈ R := by
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hp hx)
  rw [← hr]
  exact r.2

private theorem pow_le_one_of_le_one {R : Subalgebra k K} {p : Submodule R K} (hp : p ≤ 1) :
    ∀ n : ℕ, p ^ n ≤ 1
  | 0 => by rw [pow_zero]
  | n + 1 => by
    rw [pow_succ]
    calc p ^ n * p ≤ 1 * 1 := mul_le_mul' (pow_le_one_of_le_one hp n) hp
      _ = 1 := mul_one 1

private theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R :=
  fun _ hx => mem_of_mem_of_le_one (span_le_one_of_subset h) hx

private theorem powIdeal_subset {R : Subalgebra k K} {I : IdealSheaf k K} (h : I R ⊆ R) (n : ℕ) :
    powIdeal I n R ⊆ R :=
  fun _ hx => mem_of_mem_of_le_one (_root_.Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullBand.pow_le_one_of_le_one (span_le_one_of_subset h) n) hx

private theorem idealNorm_nonneg (W : BirationalSpace k K) (J : IdealSheaf k K) (w : SeminormPoint k K) : 0 ≤ idealNorm W J w := by
  unfold idealNorm
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, f, _, rfl⟩; exact w.nonneg f)

private theorem det_mem_of_forall_mem {n : Type} [Fintype n] [DecidableEq n] (S : Subalgebra k K)
    (Mx : Matrix n n K) (h : ∀ a b, Mx a b ∈ S) : Mx.det ∈ S := by
  rw [Matrix.det_apply]
  refine S.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (S.prod_mem fun a _ => h _ _) _

private theorem jacobianMinors_subset_adjoin {e q : ℕ} (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K)
    (D : ℕ) : jacobianMinors δ θ D ⊆ Algebra.adjoin k (Set.range θ) := by
  rintro x ⟨g, C', -, -, rfl⟩
  refine det_mem_of_forall_mem _ _ fun a b => ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  simp only [Matrix.submatrix_apply, id]
  rcases C' b with c | c
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

private theorem jacobianIdeal_subset (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {e : ℕ}
    (δ : Fin e → Derivation ℤ k k) (D : ℕ) (R : Subalgebra k K) : jacobianIdeal δ D R ⊆ R := by
  apply spanIn_subset
  rintro x ⟨q, θ, -, hR, hx⟩
  exact ((L.base.spec_iff).1 hR).2.1 (jacobianMinors_subset_adjoin δ θ D hx)

end NullBand

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullBand

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem nearOnWallExtendsToBand_of_familyProperties (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) : NearOnWallExtendsToBand k := by
  intro e s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP cval _hlo hhi a b x' x P ha hb hxx hwall
  have hNE := hNP.1
  have hloc := hNP.2.2.1
  have htube := hNP.2.2.2.1
  have hcf := Fm.cubeProperties A C i Unit (fun _ => lam) (fun _ => N₁) hNE.cube
  have hlf := Fm.localizationProperties C sl F' c' hloc
  have hLeq : F'.normalizedTube = C.F.normalizedTube ∩ F'.tube F'.X := hlf.2.2.1
  have hmono : ∀ R ∈ C.space, lam ∈ monomials C.F.π R := (hcf.2.2.2.2.2.1 ()).2
  have hstl : C.IsStable (principalIdeal lam) := (hcf.2.2.2.2.2.1 ()).1
  have hq := hlf.2.2.2.2.2.1 (principalIdeal lam) hstl.1
  have hLC : ∀ u ∈ F'.normalizedTube, u ∈ C.F.normalizedTube := by
    intro u hu
    rw [hLeq] at hu
    exact hu.1
  have hlamF : ∀ R ∈ F'.X, lam ∈ R := by
    intro R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hloc.op.1 hR
    exact hdom.1 (hmono R₀ hR₀).1
  have hvF : ∀ u ∈ F'.normalizedTube, idealNorm F'.X (principalIdeal lam) u = u.v lam := by
    intro u hu
    obtain ⟨R, hR, hc⟩ := hu.1.2.2
    exact SliceConditionOfLowerCodim.idealNorm_principalIdeal L F'.var hR hc (hlamF R hR)
  have hone : ∀ u ∈ F'.normalizedTube, idealNorm F'.X (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) u = 1 := by
    intro u hu
    obtain ⟨R, hR, hc⟩ := hu.1.2.2
    unfold idealNorm
    apply le_antisymm
    · apply Real.sSup_le _ zero_le_one
      rintro t ⟨R', -, hc', f, hf, rfl⟩
      exact (hc'.2 f hf).1
    · apply le_csSup
      · refine ⟨1, ?_⟩
        rintro t ⟨R', -, hc', f, hf, rfl⟩
        exact (hc'.2 f hf).1
      · exact ⟨R, hR, hc, 1, R.one_mem, u.one.symm⟩
  have hvv : ∀ u ∈ F'.normalizedTube, idealNorm F'.X (pullback C.space (principalIdeal lam)) u = u.v lam := by
    intro u hu
    rw [(hq.2.2 u hu.1).1]
    exact TubeGluing.idealNorm_principalIdeal L hmono (hLC u hu).1
  have := TubeGluing.compactSpace_normalizedTube L (A := (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k))
  have hcl : Continuous fun u : TubeGluing.NormalizedTube (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) =>
      idealNorm F'.X (pullback C.space (principalIdeal lam)) u.1 :=
    TubeGluing.continuous_idealNorm (A := (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) _ (TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal hq.1)
  have hca : Continuous fun u : TubeGluing.NormalizedTube (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) =>
      idealNorm F'.X a u.1 :=
    TubeGluing.continuous_idealNorm (A := (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) _ (TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal ha.1)
  have hcb : Continuous fun u : TubeGluing.NormalizedTube (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) =>
      idealNorm F'.X b u.1 :=
    TubeGluing.continuous_idealNorm (A := (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) _ (TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal hb.1)
  have hposL : ∀ u : TubeGluing.NormalizedTube (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k),
      0 < idealNorm F'.X (pullback C.space (principalIdeal lam)) u.1 := by
    intro u
    have huF : u.1 ∈ F'.normalizedTube := u.2
    rw [(hq.2.2 u.1 huF.1).1]
    exact TubeGluing.idealNorm_pos L hstl.1 (hLC u.1 huF).1
  have hyp : ∀ u : TubeGluing.NormalizedTube (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k),
      Real.log (idealNorm F'.X (pullback C.space (principalIdeal lam)) u.1) = Real.log cval →
      idealNorm F'.X a u.1 ≤ x' * idealNorm F'.X b u.1 → u ∈ interior {u | P u.1} := by
    intro u hf hle
    have huF : u.1 ∈ F'.normalizedTube := u.2
    have hwallu : u.1 ∈ {w ∈ F'.normalizedTube | Real.log (idealNorm F'.X (principalIdeal lam) w) -
        Real.log (idealNorm F'.X (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) w) = Real.log cval} := by
      refine ⟨huF, ?_⟩
      rw [hvF u.1 huF, hone u.1 huF, Real.log_one, sub_zero, ← hvv u.1 huF]
      exact hf
    have hb0 : 0 ≤ idealNorm F'.X b u.1 := idealNorm_nonneg _ _ _
    have hle' : idealNorm F'.X a u.1 ≤ x * idealNorm F'.X b u.1 :=
      le_trans hle (mul_le_mul_of_nonneg_right hxx.le hb0)
    exact (TubeGluing.near_iff_mem_interior (A := (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) P u).1 (hwall u.1 hwallu hle')
  obtain ⟨η, hη, hband⟩ := exists_band_of_mem_interior
    (fun u : TubeGluing.NormalizedTube (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) =>
      Real.log (idealNorm F'.X (pullback C.space (principalIdeal lam)) u.1))
    (fun u => idealNorm F'.X a u.1) (fun u => idealNorm F'.X b u.1) (hcl.log fun u => (hposL u).ne') hca hcb
    (Real.log cval) x' (fun u => P u.1) (fun u hf hle => hyp u hf hle)
  have hZsub : ∀ R ∈ A.space, mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal A.F.π M) R ⊆ R := by
    intro R hR
    apply spanIn_subset
    rintro f ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    exact R.mul_mem (powIdeal_subset (jacobianIdeal_subset L δ D R) 2 hx₁)
      (powIdeal_subset (SliceConditionOfLowerCodim.subset_of_isCoherentIdeal L A.F.var A.F.idl R hR) M hx₂)
  have hpullF_sub : ∀ Z : IdealSheaf k A.K, (∀ R ∈ A.space, Z R ⊆ R) →
      ∀ R' ∈ C.space, pullbackIdeal i A.space Z R' ⊆ R' := by
    intro Z hZ R' _
    apply spanIn_subset
    rintro g ⟨R, hR, hdom, f, hf, rfl⟩
    exact hdom.1 (Subalgebra.mem_map.2 ⟨f, hZ R hR hf, rfl⟩)
  have hpullF_mono : ∀ Z Z' : IdealSheaf k A.K, (∀ R ∈ A.space, Z R ⊆ Z' R) →
      ∀ R', pullbackIdeal i A.space Z R' ⊆ pullbackIdeal i A.space Z' R' := by
    intro Z Z' h R' y hy
    refine Submodule.span_mono ?_ hy
    rintro g ⟨R, hR, hdom, f, hf, rfl⟩
    exact ⟨R, hR, hdom, f, h R hR hf, rfl⟩
  have hpow_in : ∀ R ∈ A.space,
      powIdeal A.F.π (2 * M₀ + M) R ⊆ mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal A.F.π M) R := by
    intro R hR
    have hps : pullback A.space A.F.π R = A.F.π R := L.idls.pull_self A.F.var A.F.idl hR
    have hpq : Submodule.span R (A.F.π R) ^ M₀ ≤ Submodule.span R (jacobianIdeal δ D R) := by
      intro y hy
      have hy' : y ∈ powIdeal A.boundaryIdeal M₀ R := by
        show y ∈ ((Submodule.span R (pullback A.F.X A.F.π R) ^ M₀ : Submodule R A.K) : Set A.K)
        rw [hps]
        exact hy
      exact Submodule.subset_span (hNE.jj R hR hy')
    have hle : Submodule.span R (A.F.π R) ^ (2 * M₀ + M) ≤
        Submodule.span R (jacobianIdeal δ D R) ^ 2 * Submodule.span R (A.F.π R) ^ M := by
      rw [show 2 * M₀ + M = M₀ + M₀ + M by ring, pow_add, pow_add, sq]
      exact mul_le_mul' (mul_le_mul' hpq hpq) le_rfl
    have hmul : Submodule.span R (jacobianIdeal δ D R) ^ 2 * Submodule.span R (A.F.π R) ^ M ≤
        Submodule.span R {f | ∃ a ∈ powIdeal (jacobianIdeal δ D) 2 R, ∃ b ∈ powIdeal A.F.π M R, f = a * b} := by
      rw [Submodule.mul_le]
      intro m hm n hn
      exact Submodule.subset_span ⟨m, hm, n, hn, rfl⟩
    intro y hy
    exact hmul (hle hy)
  have hlow : ∀ u ∈ C.F.normalizedTube, Real.exp (-(2 * M₀ + M : ℝ)) ≤
      idealNorm C.space (pullbackIdeal i A.space (mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal A.F.π M))) u := by
    intro u hu
    obtain ⟨w, hw, -, hπ, hn, -⟩ := hcf.2.2.2.2.2.2.1 u hu.1
    have hidl : IsCoherentIdeal A.space (powIdeal A.F.π (2 * M₀ + M)) := (L.idls.ops A.F.idl A.F.idl).2.2.1 _
    have hπw : A.idealNorm A.F.π w = Real.exp (-1) := hπ.symm.trans hu.2
    have e1 : C.idealNorm (pullbackIdeal i A.space (powIdeal A.F.π (2 * M₀ + M))) u =
        Real.exp (-(2 * M₀ + M : ℝ)) := by
      rw [hn _ hidl, TubeGluing.idealNorm_powIdeal L A.F.idl hw, hπw, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [← e1]
    exact SliceConditionOfLowerCodim.idealNorm_le_of_subset (hpullF_sub _ hZsub) (fun R' _ => hpullF_mono _ _ hpow_in R') u
  have hM : (0 : ℝ) ≤ 2 * M₀ + M := by positivity
  refine ⟨min (η / 2) ((-(2 * M₀ + M : ℝ) - Real.log cval) / 2),
    lt_min (half_pos hη) (by linarith), ?_⟩
  intro u hu hε
  have hε1 := le_trans hε (min_le_left _ _)
  have hε2 := le_trans hε (min_le_right _ _)
  have hlog : Real.log (u.v lam) < -(2 * M₀ + M : ℝ) := by
    have := (abs_le.1 hε2).2
    linarith
  have hv0 : 0 < u.v lam := by
    rcases (u.nonneg lam).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.log_zero] at hlog
      linarith
  have hvlt : u.v lam < Real.exp (-(2 * M₀ + M : ℝ)) := by
    rw [← Real.exp_log hv0]
    exact Real.exp_lt_exp.2 hlog
  have hut : u ∈ F'.tube F'.X := htube u hu.1 (lt_of_lt_of_le hvlt (hlow u hu))
  have huL : u ∈ F'.normalizedTube := by
    rw [hLeq]
    exact ⟨hu, hut⟩
  refine ⟨huL, fun hle => hband ⟨u, huL⟩ ?_ hle⟩
  show |Real.log (idealNorm F'.X (pullback C.space (principalIdeal lam)) u) - Real.log cval| < η
  rw [hvv u huL]
  have := (abs_le.1 hε1)
  rw [abs_lt]
  constructor <;> linarith

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
