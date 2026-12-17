import LargeCharacteristic.Stage.FirstStep
import LargeCharacteristic.Excellent.LocalOnSpec

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Excellent

variable {d : ℕ} {X : Scheme.{u}}

theorem isNoetherianRing_isReduced_of_resolutionHypotheses (hX : ExcellentHypotheses d X)
    (U : X.affineOpens) : IsNoetherianRing Γ(X, U) ∧ IsReduced Γ(X, U) := by
  have : AlgebraicGeometry.IsReduced X := hX.2.1
  exact ⟨isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U, inferInstance⟩

private theorem exists_pow_mul_eq_zero {A : Type*} [CommRing A] (g w : A) (t : Finset A)
    (h : ∀ y ∈ t, ∃ n : ℕ, g ^ n * (w * y) = 0) : ∃ N : ℕ, ∀ y ∈ t, g ^ N * (w * y) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t ha ih =>
    obtain ⟨N, hN⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨n, hn⟩ := h a (Finset.mem_insert_self a t)
    refine ⟨n + N, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [pow_add, mul_comm (g ^ n) (g ^ N), mul_assoc, hn, mul_zero]
    · rw [pow_add, mul_assoc, hN y hy, mul_zero]

private theorem map_annihilatorSum_away {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] (g : A) [IsLocalization.Away g B] :
    (annihilatorSum A).map (algebraMap A B) = annihilatorSum B := by
  classical
  have hmin : ∀ Q : Ideal B, Q ∈ minimalPrimes B ↔ Q.comap (algebraMap A B) ∈ minimalPrimes A := by
    intro Q
    have e : minimalPrimes B = ((⊥ : Ideal A).map (algebraMap A B)).minimalPrimes := by
      rw [Ideal.map_bot]
    rw [e, IsLocalization.minimalPrimes_map (Submonoid.powers g) B]
    rfl
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, annihilatorSum, Ideal.span_le]
    rintro u ⟨P, hP, hPu⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hPp : P.IsPrime := hP.1.1
    by_cases hg : g ∈ P
    · have h0 : algebraMap A B u = 0 := by
        have h1 : algebraMap A B u * algebraMap A B g = 0 := by
          rw [← map_mul, hPu g hg, map_zero]
        exact (IsUnit.mul_left_eq_zero (IsLocalization.Away.algebraMap_isUnit g)).1 h1
      rw [h0]
      exact Ideal.zero_mem _
    · have hdisj : Disjoint (Submonoid.powers g : Set A) (P : Set A) := by
        refine Set.disjoint_left.2 fun z hz hzP => ?_
        obtain ⟨n, rfl⟩ := hz
        exact hg (hPp.mem_of_pow_mem n hzP)
      refine Ideal.subset_span ⟨P.map (algebraMap A B), ?_, fun z hz => ?_⟩
      · rw [hmin]
        have := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) B hPp hdisj
        rw [Ideal.under] at this
        rw [this]
        exact hP
      · obtain ⟨⟨p, m⟩, hpm⟩ :=
          (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) B).1 hz
        have h1 : algebraMap A B u * z * algebraMap A B m = 0 := by
          rw [mul_assoc, hpm, ← map_mul, hPu _ p.2, map_zero]
        exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units B m)).1 h1
  · rw [annihilatorSum, Ideal.span_le]
    rintro v ⟨Q, hQ, hQv⟩
    rw [SetLike.mem_coe]
    set P := Q.comap (algebraMap A B) with hPdef
    have hP : P ∈ minimalPrimes A := (hmin Q).1 hQ
    obtain ⟨⟨w, m⟩, hwm⟩ := IsLocalization.surj (Submonoid.powers g) v
    have hzero : ∀ y ∈ P, ∃ n : ℕ, g ^ n * (w * y) = 0 := by
      intro y hy
      have h1 : algebraMap A B (w * y) = 0 := by
        rw [map_mul, ← hwm, mul_comm v, mul_assoc, hQv _ hy, mul_zero]
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B _).1 h1
      exact ⟨n, hn⟩
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian P : P.FG)
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero g w s fun y hy => hzero y (hs ▸ Ideal.subset_span hy)
    have hNP : ∀ y ∈ P, g ^ N * (w * y) = 0 := by
      intro y hy
      rw [← hs] at hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hN y hy
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add, mul_add, ha, hb, add_zero]
      | smul c a _ ha =>
        rw [smul_eq_mul, mul_left_comm w c, mul_left_comm, ha, mul_zero]
    have hu : g ^ N * w ∈ annihilatorSum A :=
      Ideal.subset_span ⟨P, hP, fun y hy => by rw [mul_assoc]; exact hNP y hy⟩
    have hunit : IsUnit (algebraMap A B (g ^ N * (m : A))) :=
      IsLocalization.map_units B (⟨g ^ N * m, Submonoid.mul_mem _ (Submonoid.pow_mem _
        (Submonoid.mem_powers g) N) m.2⟩ : Submonoid.powers g)
    rw [← Ideal.unit_mul_mem_iff_mem _ hunit]
    have e : algebraMap A B (g ^ N * (m : A)) * v = algebraMap A B (g ^ N * w) := by
      rw [map_mul, map_mul, ← hwm]
      ring
    rw [e]
    exact Ideal.mem_map_of_mem _ hu

theorem map_firstIdeal_basicOpen (hX : ExcellentHypotheses d X) (II : X.IdealSheafData)
    (U : X.affineOpens) (g : Γ(X, U)) (c : Fin 1 → ℤ) :
    (firstIdeal (II.ideal U) c).map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom =
      firstIdeal (II.ideal (X.affineBasicOpen g)) c := by
  have := (isNoetherianRing_isReduced_of_resolutionHypotheses hX U).1
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  rw [firstIdeal, firstIdeal, Ideal.map_pow, Ideal.map_mul, II.map_ideal_basicOpen U g]
  congr 2
  exact map_annihilatorSum_away g

def firstStageOn (hX : ExcellentHypotheses d X) (II : X.IdealSheafData) : Stage X where
  r := 1
  J c :=
    { ideal := fun U => firstIdeal (II.ideal U) c
      map_ideal_basicOpen := fun U g => map_firstIdeal_basicOpen hX II U g c }
  J_eq_top c hc := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.ideal_top]
    exact firstIdeal_eq_top _ c hc
  J_mul c c' U := firstIdeal_mul _ c c'
  lam := fun _ => -2
  lam_ne := fun h => by
    have := congrFun h 0
    simp at this

theorem firstStageOn_affine (hX : ExcellentHypotheses d X) (II : X.IdealSheafData)
    (U : X.affineOpens) : (firstStageOn hX II).affine U = firstStage (II.ideal U) :=
  rfl

theorem firstStageOn_S4 (hX : ExcellentHypotheses d X)
    {U₀ : Set X} {II : X.IdealSheafData} (h : StageHypotheses U₀ II) (U : X.affineOpens) :
    ((firstStageOn hX II).affine U).S4 (primesIn U₀ U) := by
  obtain ⟨hN, hR⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses hX U
  rw [firstStageOn_affine]
  refine FirstStage.S4 (II.ideal U) (primesIn U₀ U) ?_
  rintro _ ⟨x, hxU₀, rfl⟩
  have := U.2.isLocalization_stalk x
  refine ⟨inferInstance, ?_, ?_⟩
  · haveI : IsRegularLocalRing (X.presheaf.stalk (x : X)) := h.regular _ hxU₀
    have := IsRegularLocalRing.isDomain (X.presheaf.stalk (x : X))
    let e := IsLocalization.algEquiv (U.2.primeIdealOf x).asIdeal.primeCompl
      (Localization.AtPrime (U.2.primeIdealOf x).asIdeal) (X.presheaf.stalk (x : X))
    exact Function.Injective.isDomain e.toRingEquiv.toRingHom e.toRingEquiv.injective
  · intro hle
    apply h.not_mem_support _ hxU₀
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem x.2, Scheme.mem_zeroLocus_iff]
    intro g hg hxg
    have h1 : algebraMap Γ(X, U) (X.presheaf.stalk (x : X)) g ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk (x : X)) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).2 (hle hg)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 ((Scheme.mem_basicOpen' X g x).1 hxg)

end LargeCharacteristic.Excellent

end
