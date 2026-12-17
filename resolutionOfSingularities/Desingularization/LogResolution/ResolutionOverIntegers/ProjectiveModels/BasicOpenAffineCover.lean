import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.FiniteGenerationHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.DegreeScalingAwayMap

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {N d : ℕ} (g : Fin (N + 1) → A)

noncomputable abbrev aevalRingHom : MvPolynomial (Fin (N + 1)) R →+* A := (MvPolynomial.aeval g).toRingHom

variable {𝒜} in
theorem aevalRingHom_mem_of_mem_homogeneousSubmodule (hg : ∀ i, g i ∈ 𝒜 d) : ∀ n p,
    p ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n → aevalRingHom g p ∈ 𝒜 (n * d) :=
  fun _ _ hp => aeval_mem_mul_of_isHomogeneous g hg ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp)

theorem X_mem_homogeneousSubmodule_one (k : Fin (N + 1)) : (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) R) ∈
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R k)

theorem aevalRingHom_mem_span_aevalRingHom_X {n : ℕ} (hn : 1 ≤ n) {p : MvPolynomial (Fin (N + 1)) R}
    (hp : p.IsHomogeneous n) :
    aevalRingHom g p ∈ Ideal.span (Set.range fun k => aevalRingHom g (MvPolynomial.X (R := R) k)) := by
  have h1 : p ∈ Ideal.span (MvPolynomial.X '' Set.univ :
      Set (MvPolynomial (Fin (N + 1)) R)) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hmn := hp (MvPolynomial.mem_support_iff.mp hm)
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hmn
      omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    exact ⟨i, Set.mem_univ _, by simpa using hi⟩
  have h2 := Ideal.mem_map_of_mem (aevalRingHom g) h1
  rw [Ideal.map_span] at h2
  refine Ideal.span_mono ?_ h2
  rintro _ ⟨_, ⟨k, -, rfl⟩, rfl⟩
  exact ⟨k, rfl⟩

variable {𝒜 g}

theorem exists_mem_basicOpen_aevalRingHom_X
    (hsurj : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap)
    (x : Proj 𝒜) : ∃ k, x ∈ Proj.basicOpen 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)) := by
  classical
  by_contra h
  push Not at h
  simp only [Proj.mem_basicOpen, not_not] at h
  apply x.not_irrelevant_le
  intro z hz
  rw [← DirectSum.sum_support_decompose 𝒜 z]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h0 := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hz
    rw [GradedRing.proj_apply] at h0
    rw [h0]
    exact zero_mem _
  · have hc : (DirectSum.decompose 𝒜 z i : A) ^ d ∈ 𝒜 (i * d) := by
      have := SetLike.pow_mem_graded d (SetLike.coe_mem (DirectSum.decompose 𝒜 z i))
      rwa [smul_eq_mul, mul_comm] at this
    obtain ⟨p, hp, hpc⟩ := Submodule.mem_map.mp (hsurj i hi hc)
    have hspan := aevalRingHom_mem_span_aevalRingHom_X g hi ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp)
    have hle : Ideal.span (Set.range fun k => aevalRingHom g (MvPolynomial.X (R := R) k)) ≤
        x.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact h k
    have hmem := hle hspan
    change (MvPolynomial.aeval g) p ∈ _ at hmem
    rw [show (MvPolynomial.aeval g) p = _ from hpc] at hmem
    exact x.isPrime.mem_of_pow_mem d hmem

theorem one_mul_pos_of_one_le (hd : 1 ≤ d) : 0 < 1 * d := by omega

noncomputable def basicOpenAffineCover (hd : 1 ≤ d) (hg : ∀ i, g i ∈ 𝒜 d)
    (hsurj : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap) :
    (Proj 𝒜).AffineOpenCover.{0} where
  I₀ := Fin (N + 1)
  X k := .of (Away 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)))
  f k := Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)) (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k)) (one_mul_pos_of_one_le hd)
  idx x := (exists_mem_basicOpen_aevalRingHom_X hsurj x).choose
  covers x := by
    have := (exists_mem_basicOpen_aevalRingHom_X hsurj x).choose_spec
    rw [← Proj.opensRange_awayι 𝒜 _ (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one _)) (one_mul_pos_of_one_le hd)] at this
    exact this

variable (hd : 1 ≤ d) (hg : ∀ i, g i ∈ 𝒜 d)

noncomputable def chartToProjectiveSpace (k : Fin (N + 1)) :
    Spec (.of (Away 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)))) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) :=
  Spec.map (CommRingCat.ofHom (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (MvPolynomial.X k))) ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X k)
      (X_mem_homogeneousSubmodule_one k) one_pos

include hd in
theorem chartToProjectiveSpace_pullback_comm (k l : Fin (N + 1)) :
    pullback.fst (Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)) (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k))
        (one_mul_pos_of_one_le hd))
      (Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) l)) (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one l))
        (one_mul_pos_of_one_le hd)) ≫ chartToProjectiveSpace hg k =
    pullback.snd _ _ ≫ chartToProjectiveSpace hg l := by
  have hx : aevalRingHom g (MvPolynomial.X k * MvPolynomial.X l) =
      aevalRingHom g (MvPolynomial.X (R := R) k) * aevalRingHom g (MvPolynomial.X l) := map_mul _ _ _
  rw [← cancel_epi (Proj.pullbackAwayιIso 𝒜 (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k)) (one_mul_pos_of_one_le hd)
    (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one l)) (one_mul_pos_of_one_le hd) hx).inv, Proj.pullbackAwayιIso_inv_fst_assoc,
    Proj.pullbackAwayιIso_inv_snd_assoc]
  simp only [chartToProjectiveSpace]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  have e1 : CommRingCat.ofHom (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (MvPolynomial.X k)) ≫
      CommRingCat.ofHom (awayMap 𝒜 (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one l)) hx) =
      CommRingCat.ofHom (awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (X_mem_homogeneousSubmodule_one l) rfl) ≫
      CommRingCat.ofHom (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg)
        (MvPolynomial.X k * MvPolynomial.X l)) := by
    ext a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply]
    exact congrArg val (awayMapOfDegreeScaling_awayMap (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (X_mem_homogeneousSubmodule_one l) rfl hx a).symm
  have e2 : CommRingCat.ofHom (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (MvPolynomial.X l)) ≫
      CommRingCat.ofHom (awayMap 𝒜 (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k)) (hx.trans (mul_comm _ _))) =
      CommRingCat.ofHom (awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (X_mem_homogeneousSubmodule_one k) (mul_comm _ _)) ≫
      CommRingCat.ofHom (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg)
        (MvPolynomial.X k * MvPolynomial.X l)) := by
    ext a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply]
    exact congrArg val (awayMapOfDegreeScaling_awayMap (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (X_mem_homogeneousSubmodule_one k) (mul_comm _ _)
      (hx.trans (mul_comm _ _)) a).symm
  rw [e1, e2, Spec.map_comp_assoc, Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι,
    Proj.SpecMap_awayMap_awayι]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding
