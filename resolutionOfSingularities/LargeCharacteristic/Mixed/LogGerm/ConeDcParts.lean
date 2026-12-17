import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogGerm.Compare
import LargeCharacteristic.Mixed.LogGerm.ConeCompletion
import LargeCharacteristic.Mixed.LogGerm.Nil
import LargeCharacteristic.Mixed.LogGerm.StratumInv
import LargeCharacteristic.Mixed.LogGerm.ConeStratumSteps
import LargeCharacteristic.Foundations.FiniteAlgebraRank

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Fraction

variable (σ : Type) (A : Type u) [CommRing A] [IsDomain A]

def coneFracMap [IsDomain (MvPowerSeries σ A)] :
    FractionRing (MvPolynomial σ A) →+* FractionRing (MvPowerSeries σ A) :=
  IsFractionRing.lift (A := MvPolynomial σ A) (K := FractionRing (MvPolynomial σ A))
    (g := (algebraMap (MvPowerSeries σ A) (FractionRing (MvPowerSeries σ A))).comp
      MvPolynomial.coeToMvPowerSeries.ringHom)
    ((IsFractionRing.injective (MvPowerSeries σ A) (FractionRing (MvPowerSeries σ A))).comp
      (MvPolynomial.coe_injective σ A))

end Fraction

section CharpolyQuotient

theorem coneDcParts_charpoly_quotient {R E : Type*} [CommRing R] [IsDomain R] [CommRing E]
    [Algebra R E] [Module.Finite R E] (I : Ideal E) (hI : I ≤ nilradical E)
    [Module.Finite R (E ⧸ I)] {L : Type*} [Field L] (j : FractionRing R →+* L) (z : E) (θ : L) :
    Polynomial.eval₂ j θ (genericCharpoly R E z) = 0 ↔
      Polynomial.eval₂ j θ (genericCharpoly R (E ⧸ I) (Ideal.Quotient.mk I z)) = 0 :=
  nil_charpoly_quotient_roots I hI j z θ

end CharpolyQuotient

section BaseChange

variable {A : Type u} [CommRing A] {H : Type u} [CommRing H] [Algebra A H]
  (𝒜 : ℕ → Submodule A H) [GradedAlgebra 𝒜]
  [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
  {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

private theorem coneDcPartsNdcp2_map_monomial_mem (hX : ∀ z, φ (MvPolynomial.X z) ∈ 𝒜 (deg z))
    (u : σ →₀ ℕ) (a : A) : φ (MvPolynomial.monomial u a) ∈ 𝒜 (Finsupp.weight deg u) := by
  rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq, map_mul, AlgHom.commutes, Finsupp.prod, map_prod,
    Finsupp.weight_apply, Finsupp.sum]
  have h0 : algebraMap A H a ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 a
  have h1 : ∏ i ∈ u.support, φ (MvPolynomial.X i ^ u i) ∈ 𝒜 (∑ i ∈ u.support, u i • deg i) := by
    simp only [map_pow]
    exact SetLike.prod_pow_mem_graded 𝒜 deg (fun i => φ (MvPolynomial.X i)) u (fun k _ => hX k)
  simpa using SetLike.mul_mem_graded h0 h1

private theorem coneDcPartsNdcp2_decompose_map (hX : ∀ z, φ (MvPolynomial.X z) ∈ 𝒜 (deg z))
    (P : MvPolynomial σ A) (c : ℕ) :
    (DirectSum.decompose 𝒜 (φ P) c : H) =
      φ (MvPolynomial.weightedHomogeneousComponent deg c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have hm := coneDcPartsNdcp2_map_monomial_mem 𝒜 hX u a
    have hw : MvPolynomial.monomial u a ∈
        MvPolynomial.weightedHomogeneousSubmodule A deg (Finsupp.weight deg u) := by
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      exact MvPolynomial.isWeightedHomogeneous_monomial deg u a rfl
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem hw]
    by_cases hc : c = Finsupp.weight deg u
    · subst hc
      rw [if_pos rfl, DirectSum.decompose_of_mem_same 𝒜 hm]
    · rw [if_neg hc, map_zero, DirectSum.decompose_of_mem_ne 𝒜 hm (Ne.symm hc)]
  | add p q hp hq =>
    rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hp, hq,
      map_add, map_add]

private def coneDcPartsNdcp2Trunc (N : ℕ) (f : MvPowerSeries σ A) : MvPolynomial σ A :=
  ∑ t ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => N)).filter (fun t => ∀ i, t i < N),
    MvPolynomial.monomial t (MvPowerSeries.coeff t f)

private theorem coneDcPartsNdcp2_coeff_trunc (N : ℕ) (f : MvPowerSeries σ A) (t : σ →₀ ℕ) :
    MvPolynomial.coeff t (coneDcPartsNdcp2Trunc N f) =
      if ∀ i, t i < N then MvPowerSeries.coeff t f else 0 := by
  rw [coneDcPartsNdcp2Trunc, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  congr 1
  apply propext
  simp only [Finset.mem_filter, Finset.mem_Iic]
  exact ⟨fun h => h.2, fun h => ⟨Finsupp.le_def.mpr fun i => by simpa using (h i).le, h⟩⟩

private theorem coneDcPartsNdcp2_mem_span_of_coeff (N : ℕ) (s : Finset σ) :
    ∀ g : MvPowerSeries σ A, (∀ t : σ →₀ ℕ, (∀ i ∈ s, t i < N) → MvPowerSeries.coeff t g = 0) →
      g ∈ Ideal.span (Set.range fun i : σ => (MvPowerSeries.X i : MvPowerSeries σ A) ^ N) := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have : g = 0 := by
      ext t
      simpa using hg t (by simp)
    rw [this]
    exact Ideal.zero_mem _
  | insert j s hj ih =>
    intro g hg
    let g₁ : MvPowerSeries σ A := fun t => if t j < N then MvPowerSeries.coeff t g else 0
    have hg₁ : ∀ t, MvPowerSeries.coeff t g₁ = if t j < N then MvPowerSeries.coeff t g else 0 :=
      fun t => rfl
    have h₁ : g₁ ∈ Ideal.span (Set.range fun i : σ => (MvPowerSeries.X i : MvPowerSeries σ A) ^ N) := by
      apply ih
      intro t ht
      rw [hg₁]
      split_ifs with htj
      · apply hg
        intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact htj
        · exact ht i hi
      · rfl
    have h₂ : (MvPowerSeries.X j : MvPowerSeries σ A) ^ N ∣ g - g₁ := by
      rw [MvPowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, hg₁, if_pos hm, sub_self]
    obtain ⟨q, hq⟩ := h₂
    have : g = g₁ + (MvPowerSeries.X j) ^ N * q := by rw [← hq]; ring
    rw [this]
    exact Ideal.add_mem _ h₁ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))

private theorem coneDcPartsNdcp2_sub_trunc_mem (N : ℕ) (f : MvPowerSeries σ A) :
    f - (coneDcPartsNdcp2Trunc N f : MvPowerSeries σ A) ∈
      Ideal.span (Set.range fun i : σ => (MvPowerSeries.X i : MvPowerSeries σ A) ^ N) := by
  apply coneDcPartsNdcp2_mem_span_of_coeff N Finset.univ
  intro t ht
  rw [map_sub, MvPolynomial.coeff_coe, coneDcPartsNdcp2_coeff_trunc, if_pos (fun i => ht i (by simp)),
    sub_self]

private theorem coneDcPartsNdcp2_le_weight (hpos : ∀ z, 0 < deg z) (t : σ →₀ ℕ) (i : σ) :
    t i ≤ Finsupp.weight deg t := by
  by_cases hi : t i = 0
  · rw [hi]; exact Nat.zero_le _
  · calc t i ≤ t i • deg i := by
          rw [smul_eq_mul]; exact Nat.le_mul_of_pos_right _ (hpos i)
      _ ≤ Finsupp.weight deg t := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          exact Finset.single_le_sum (f := fun k => t k • deg k) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hi)

private theorem coneDcPartsNdcp2_component_zero (h𝒜 : IsConeCompletionData 𝒜 deg φ) (b : ℕ) :
    coneComponent 𝒜 b 0 = 0 := by
  obtain ⟨-, -, hadd, -, -, -, -⟩ := coneComponent_spec 𝒜 h𝒜
  have h := hadd b 0 0
  rw [add_zero] at h
  linear_combination -h

private theorem coneDcPartsNdcp2_component_eq_zero (h𝒜 : IsConeCompletionData 𝒜 deg φ) (N : ℕ)
    {z : coneCompletion 𝒜}
    (hz : z ∈ Ideal.span
      (Set.range fun i : σ => algebraMap H (coneCompletion 𝒜) (φ (MvPolynomial.X i)) ^ N)) :
    ∀ b < N, coneComponent 𝒜 b z = 0 := by
  obtain ⟨-, hof, hadd, hmul, -, -, -⟩ := coneComponent_spec 𝒜 h𝒜
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro b hb
    dsimp only
    rw [← map_pow, hof]
    apply DirectSum.decompose_of_mem_ne 𝒜 (SetLike.pow_mem_graded N (h𝒜.map_X i))
    have := h𝒜.deg_pos i
    intro h
    rw [smul_eq_mul] at h
    nlinarith
  | zero => intro b _; exact coneDcPartsNdcp2_component_zero 𝒜 h𝒜 b
  | add x y _ _ hx hy => intro b hb; rw [hadd, hx b hb, hy b hb, add_zero]
  | smul r x _ hx =>
    intro b hb
    rw [smul_eq_mul, hmul]
    apply Finset.sum_eq_zero
    intro c _
    rw [hx (b - c) (by omega), mul_zero]

private theorem coneDcPartsNdcp2_linearIndependent (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    (ψ : MvPowerSeries σ A →+* coneCompletion 𝒜)
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom)
    {ι : Type*} [Fintype ι] (g : ι → H) (d : ι → ℕ) (hg : ∀ j, g j ∈ 𝒜 (d j))
    (hli : ∀ p : ι → MvPolynomial σ A, ∑ j, φ (p j) * g j = 0 → ∀ j, p j = 0)
    (f : ι → MvPowerSeries σ A)
    (hf : ∑ j, ψ (f j) * algebraMap H (coneCompletion 𝒜) (g j) = 0) :
    ∀ j, f j = 0 := by
  obtain ⟨-, hof, hadd, -, -, -, -⟩ := coneComponent_spec 𝒜 h𝒜
  intro j₀
  ext t
  rw [map_zero]
  set c := Finsupp.weight deg t with hc
  set b := c + d j₀ with hb
  set N := b + 1 with hN
  have hψp : ∀ p : MvPolynomial σ A, ψ (p : MvPowerSeries σ A) = algebraMap H _ (φ p) :=
    fun p => RingHom.congr_fun hψ p
  have hX : ∀ i, ψ (MvPowerSeries.X i) = algebraMap H _ (φ (MvPolynomial.X i)) := fun i => by
    rw [← MvPolynomial.coe_X, hψp]
  set Q := Ideal.span
    (Set.range fun i : σ => algebraMap H (coneCompletion 𝒜) (φ (MvPolynomial.X i)) ^ N) with hQ
  have hspan : Ideal.map ψ
      (Ideal.span (Set.range fun i : σ => (MvPowerSeries.X i : MvPowerSeries σ A) ^ N)) ≤ Q := by
    rw [Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    apply Ideal.subset_span
    exact ⟨i, by simp only [map_pow, hX]⟩
  have hmem : ∀ j, ψ (f j) - algebraMap H _ (φ (coneDcPartsNdcp2Trunc N (f j))) ∈ Q := by
    intro j
    have h := hspan (Ideal.mem_map_of_mem ψ (coneDcPartsNdcp2_sub_trunc_mem N (f j)))
    rwa [map_sub, hψp] at h
  have hsplit : ∑ j, ψ (f j) * algebraMap H _ (g j) =
      algebraMap H (coneCompletion 𝒜) (∑ j, φ (coneDcPartsNdcp2Trunc N (f j)) * g j) +
        ∑ j, (ψ (f j) - algebraMap H _ (φ (coneDcPartsNdcp2Trunc N (f j)))) *
          algebraMap H _ (g j) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  have hYQ : ∑ j, (ψ (f j) - algebraMap H _ (φ (coneDcPartsNdcp2Trunc N (f j)))) *
      algebraMap H (coneCompletion 𝒜) (g j) ∈ Q :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hmem j)
  have hdec : (DirectSum.decompose 𝒜 (∑ j, φ (coneDcPartsNdcp2Trunc N (f j)) * g j) b : H) = 0 := by
    have h1 := congrArg (coneComponent 𝒜 b) (hsplit.symm.trans hf)
    rw [hadd, hof, coneDcPartsNdcp2_component_eq_zero 𝒜 h𝒜 N hYQ b (by omega), add_zero,
      coneDcPartsNdcp2_component_zero 𝒜 h𝒜] at h1
    exact h1
  have hproj : ∀ x : H, (DirectSum.decompose 𝒜 x b : H) = GradedRing.proj 𝒜 b x :=
    fun x => (GradedRing.proj_apply 𝒜 b x).symm
  have hdec' : ∑ j, φ (if d j ≤ b then MvPolynomial.weightedHomogeneousComponent deg (b - d j)
      (coneDcPartsNdcp2Trunc N (f j)) else 0) * g j = 0 := by
    rw [hproj, map_sum] at hdec
    rw [← hdec]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hproj, DirectSum.coe_decompose_mul_of_right_mem 𝒜 b (hg j)]
    split_ifs with hj
    · rw [coneDcPartsNdcp2_decompose_map 𝒜 h𝒜.map_X]
    · rw [map_zero, zero_mul]
  have hp := hli _ hdec' j₀
  rw [if_pos (by omega), show b - d j₀ = c by omega] at hp
  have hcoeff := congrArg (MvPolynomial.coeff t) hp
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl, coneDcPartsNdcp2_coeff_trunc,
    if_pos, MvPolynomial.coeff_zero_apply] at hcoeff
  · exact hcoeff
  · intro i
    have := coneDcPartsNdcp2_le_weight h𝒜.deg_pos t i
    omega

private theorem coneDcPartsNdcp2_isNoetherianRing (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    IsNoetherianRing H := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial σ A) H := h𝒜.finite
  exact IsNoetherianRing.of_finite (MvPolynomial σ A) H

private theorem coneDcPartsNdcp2_map_sub_C_mem (p : MvPolynomial σ A) :
    φ p - algebraMap A H (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range fun i : σ => φ (MvPolynomial.X i)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.constantCoeff_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    convert Ideal.add_mem _ hp hq using 1
    ring
  | mul_X p i _ =>
    rw [map_mul, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem coneDcPartsNdcp2_decompose_mem (h𝒜 : IsConeCompletionData 𝒜 deg φ) :
    ∃ D : ℕ, ∀ e, D < e → ∀ x : H,
      (DirectSum.decompose 𝒜 x e : H) ∈ Ideal.span (Set.range fun i : σ => φ (MvPolynomial.X i)) := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial σ A) H := h𝒜.finite
  obtain ⟨s, hs⟩ := Module.finite_def.mp this
  set K := Ideal.span (Set.range fun i : σ => φ (MvPolynomial.X i)) with hK
  have hKh : K.IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ (by rintro _ ⟨i, rfl⟩; exact ⟨deg i, h𝒜.map_X i⟩)
  refine ⟨s.sup fun g => (DirectSum.decompose 𝒜 g).support.sup id, fun e he x => ?_⟩
  have hgen : ∀ g ∈ s, GradedAlgebra.proj 𝒜 e g = 0 := by
    intro g hg
    rw [GradedAlgebra.proj_apply]
    by_contra hne
    have hmem : e ∈ (DirectSum.decompose 𝒜 g).support := by
      rw [DFinsupp.mem_support_iff]
      intro h0
      exact hne (by rw [h0]; rfl)
    have h1 := Finset.le_sup (f := id) hmem
    have h2 := Finset.le_sup (f := fun g => (DirectSum.decompose 𝒜 g).support.sup id) hg
    simp only [id] at h1 h2
    omega
  have hx : x ∈ Submodule.span (MvPolynomial σ A) (s : Set H) := by rw [hs]; trivial
  have key : ∀ y ∈ Submodule.span (MvPolynomial σ A) (s : Set H),
      ∃ y' ∈ Submodule.span A (s : Set H), y - y' ∈ K := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨y, Submodule.subset_span hy, by rw [sub_self]; exact K.zero_mem⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [sub_self]; exact K.zero_mem⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', hy', hy''⟩ := hy
      obtain ⟨z', hz', hz''⟩ := hz
      exact ⟨y' + z', Submodule.add_mem _ hy' hz', by
        convert K.add_mem hy'' hz'' using 1; ring⟩
    | smul p y _ hy =>
      obtain ⟨y', hy', hy''⟩ := hy
      refine ⟨MvPolynomial.constantCoeff p • y', Submodule.smul_mem _ _ hy', ?_⟩
      have h1 := coneDcPartsNdcp2_map_sub_C_mem (φ := φ) p
      have e1 : p • y = φ p * y := rfl
      have e2 : MvPolynomial.constantCoeff p • y' =
          algebraMap A H (MvPolynomial.constantCoeff p) * y' := Algebra.smul_def _ _
      rw [e1, e2]
      have : φ p * y - algebraMap A H (MvPolynomial.constantCoeff p) * y' =
          (φ p - algebraMap A H (MvPolynomial.constantCoeff p)) * y +
            algebraMap A H (MvPolynomial.constantCoeff p) * (y - y') := by ring
      rw [this]
      exact K.add_mem (K.mul_mem_right _ h1) (K.mul_mem_left _ hy'')
  obtain ⟨y', hy', hyK⟩ := key x hx
  have hy0 : GradedAlgebra.proj 𝒜 e y' = 0 := by
    have : Submodule.span A (s : Set H) ≤ LinearMap.ker (GradedAlgebra.proj 𝒜 e) := by
      rw [Submodule.span_le]
      intro g hg
      exact hgen g hg
    exact this hy'
  have hxe : (DirectSum.decompose 𝒜 x e : H) =
      (DirectSum.decompose 𝒜 (x - y') e : H) + GradedAlgebra.proj 𝒜 e y' := by
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_sub, DFinsupp.sub_apply, Submodule.coe_sub]
    ring
  rw [hxe, hy0, add_zero]
  exact hKh e hyK

private theorem coneDcPartsNdcp2_pow_le (h𝒜 : IsConeCompletionData 𝒜 deg φ) [IsNoetherianRing H] :
    ∃ N : ℕ, (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ N ≤
      Ideal.span (Set.range fun i : σ => φ (MvPolynomial.X i)) := by
  obtain ⟨D, hD⟩ := coneDcPartsNdcp2_decompose_mem 𝒜 h𝒜
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  intro x hx
  have hx0 : GradedRing.proj 𝒜 0 x = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 x).mp hx
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  apply Ideal.sum_mem
  intro e _
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [← GradedRing.proj_apply, hx0]
    exact Ideal.zero_mem _
  · refine ⟨D + 1, ?_⟩
    have hm : ((DirectSum.decompose 𝒜 x e : H)) ^ (D + 1) ∈ 𝒜 ((D + 1) • e) :=
      SetLike.pow_mem_graded _ (SetLike.coe_mem _)
    rw [← DirectSum.decompose_of_mem_same 𝒜 hm]
    apply hD
    rw [smul_eq_mul]
    nlinarith

private theorem coneDcPartsNdcp2_mem_of_eval [IsLocalRing (coneCompletion 𝒜)] (y : coneCompletion 𝒜)
    (hy : AdicCompletion.evalₐ (HomogeneousIdeal.irrelevant 𝒜).toIdeal 1 y = 0) :
    y ∈ maximalIdeal (coneCompletion 𝒜) := by
  set I := (HomogeneousIdeal.irrelevant 𝒜).toIdeal with hI
  by_contra hmax
  have hu : IsUnit y := by
    by_contra h
    exact hmax ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : Ideal.Quotient.mk (I ^ 1) (1 : H) = 0 := by
    rw [map_one, ← map_one (AdicCompletion.evalₐ I 1), ← hv, map_mul, hy, zero_mul]
  have h2 : (1 : H) ∈ I := by
    rw [← pow_one I]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have h3 : GradedRing.proj 𝒜 0 (1 : H) = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 1).mp h2
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem] at h3
  have h4 : (1 : coneCompletion 𝒜) = 0 := by
    rw [← map_one (algebraMap H (coneCompletion 𝒜)), h3, map_zero]
  exact one_ne_zero h4

private theorem coneDcPartsNdcp2_homogeneous_mem [IsLocalRing (coneCompletion 𝒜)] (k : ℕ) (h : H)
    (hk : 0 < k) (hh : h ∈ 𝒜 k) :
    algebraMap H (coneCompletion 𝒜) h ∈ maximalIdeal (coneCompletion 𝒜) := by
  apply coneDcPartsNdcp2_mem_of_eval 𝒜
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, pow_one]
  apply (HomogeneousIdeal.mem_irrelevant_iff 𝒜 _).mpr
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hh (by omega)]

private theorem coneDcPartsNdcp2_residue (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    [IsLocalRing (coneCompletion 𝒜)] (z : coneCompletion 𝒜) : ∃ c : A,
      z - algebraMap H (coneCompletion 𝒜) (algebraMap A H c) ∈ maximalIdeal (coneCompletion 𝒜) := by
  set I := (HomogeneousIdeal.irrelevant 𝒜).toIdeal with hI
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 z)
  have hw0 := SetLike.coe_mem (DirectSum.decompose 𝒜 w 0)
  obtain ⟨c, hc⟩ := h𝒜.zero_eq _ hw0
  refine ⟨c, coneDcPartsNdcp2_mem_of_eval 𝒜 _ ?_⟩
  have hmem : w - (DirectSum.decompose 𝒜 w 0 : H) ∈ I ^ 1 := by
    rw [pow_one]
    apply (HomogeneousIdeal.mem_irrelevant_iff 𝒜 _).mpr
    rw [map_sub, GradedRing.proj_apply, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same 𝒜 hw0, sub_self]
  rw [map_sub, ← hw, hc, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.evalₐ_of, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

private theorem coneDcPartsNdcp2_residue_mem [IsLocalRing (coneCompletion 𝒜)]
    (ψ : MvPowerSeries σ A →+* coneCompletion 𝒜)
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom)
    (hfin : ψ.Finite) (c : A) :
    algebraMap H (coneCompletion 𝒜) (algebraMap A H c) ∈ maximalIdeal (coneCompletion 𝒜) ↔
      c ∈ maximalIdeal A := by
  constructor
  · intro h
    by_contra hc
    have hu : IsUnit c := by
      by_contra h'
      exact hc ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h'))
    exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp h)
      ((hu.map (algebraMap A H)).map (algebraMap H _))
  · intro hc
    have hP : (Ideal.comap ψ (maximalIdeal (coneCompletion 𝒜))).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' ψ hfin.to_isIntegral _
    have hEq := IsLocalRing.eq_maximalIdeal hP
    have hC : MvPowerSeries.C c ∈ maximalIdeal (MvPowerSeries σ A) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        MvPowerSeries.constantCoeff_C]
      exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hc)
    rw [← hEq, Ideal.mem_comap] at hC
    have e : ψ (MvPowerSeries.C c) = algebraMap H _ (algebraMap A H c) := by
      rw [← MvPolynomial.coe_C]
      have := RingHom.congr_fun hψ (MvPolynomial.C c)
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [this, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rwa [e] at hC

private theorem coneDcPartsNdcp2_mem_span (h𝒜 : IsConeCompletionData 𝒜 deg φ)
    (ψ : MvPowerSeries σ A →+* coneCompletion 𝒜)
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom)
    (hfin : ψ.Finite) :
    letI := ψ.toAlgebra; ∀ z : coneCompletion 𝒜, z ∈ Submodule.span (MvPowerSeries σ A)
        (Set.range (algebraMap H (coneCompletion 𝒜))) := by
  let := ψ.toAlgebra
  have : Module.Finite (MvPowerSeries σ A) (coneCompletion 𝒜) := hfin
  have := coneDcPartsNdcp2_isNoetherianRing 𝒜 h𝒜
  intro z
  set I := (HomogeneousIdeal.irrelevant 𝒜).toIdeal with hI
  set K := Ideal.span (Set.range fun i : σ => φ (MvPolynomial.X i)) with hK
  set J : Ideal (MvPowerSeries σ A) := Ideal.span (Set.range MvPowerSeries.X) with hJ
  set M := Submodule.span (MvPowerSeries σ A) (Set.range (algebraMap H (coneCompletion 𝒜)))
    with hM
  have hX : ∀ i, ψ (MvPowerSeries.X i) = algebraMap H _ (φ (MvPolynomial.X i)) := fun i => by
    rw [← MvPolynomial.coe_X]; exact RingHom.congr_fun hψ (MvPolynomial.X i)
  obtain ⟨N, hN⟩ := coneDcPartsNdcp2_pow_le 𝒜 h𝒜
  have hle : (⊤ : Submodule (MvPowerSeries σ A) (coneCompletion 𝒜)) ≤ M ⊔ J • ⊤ := by
    intro y _
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I H N y)
    have hker : y - algebraMap H (coneCompletion 𝒜) w ∈ LinearMap.ker (AdicCompletion.eval I H N) := by
      rw [LinearMap.mem_ker, map_sub, ← hw, AdicCompletion.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.eval_of, Submodule.mkQ_apply,
        sub_self]
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval (IsNoetherian.noetherian I)] at hker
    have hK' : y - algebraMap H _ w ∈ K.map (algebraMap H (coneCompletion 𝒜)) := by
      have h1 := Submodule.smul_mono_left hN hker
      rw [Ideal.smul_top_eq_map] at h1
      exact h1
    rw [Ideal.map_span] at hK'
    have hJ' : y - algebraMap H _ w ∈
        J • (⊤ : Submodule (MvPowerSeries σ A) (coneCompletion 𝒜)) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hJ, Ideal.map_span]
      refine (Ideal.span_mono ?_) hK'
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨MvPowerSeries.X i, ⟨i, rfl⟩, hX i⟩
    have e : y = algebraMap H _ w + (y - algebraMap H _ w) := by ring
    rw [e]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨w, rfl⟩) hJ'
  have hJac : J ≤ Ideal.jacobson ⊥ := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_jacobson_bot]
    intro y
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (Module.finite_def.mp inferInstance) hJac hle
    Submodule.mem_top

open scoped TensorProduct in
private theorem coneDcPartsNdcp2_genericRank_le (h𝒜 : IsConeCompletionData 𝒜 deg φ) [IsDomain A]
    [IsDomain (MvPowerSeries σ A)]
    (ψ : MvPowerSeries σ A →+* coneCompletion 𝒜)
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom)
    (hfin : ψ.Finite) :
    letI := ψ.toAlgebra; letI := φ.toRingHom.toAlgebra;
    genericRank (MvPolynomial σ A) H ≤ genericRank (MvPowerSeries σ A) (coneCompletion 𝒜) := by
  let := ψ.toAlgebra
  let := φ.toRingHom.toAlgebra
  have : Module.Finite (MvPowerSeries σ A) (coneCompletion 𝒜) := hfin
  have : Module.Finite (MvPolynomial σ A) H := h𝒜.finite
  let F := FractionRing (MvPolynomial σ A)
  let μ : H →ₗ[MvPolynomial σ A] F ⊗[MvPolynomial σ A] H := TensorProduct.mk _ F H 1
  let S : Set H := {g | ∃ d, g ∈ 𝒜 d}
  have hspan : Submodule.span F (μ '' S) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    induction v using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul x h =>
      have e : x ⊗ₜ[MvPolynomial σ A] h = x • μ h := by
        simp [μ, TensorProduct.smul_tmul']
      rw [e]
      apply Submodule.smul_mem
      rw [← DirectSum.sum_support_decompose 𝒜 h, map_sum]
      exact Submodule.sum_mem _ fun e _ =>
        Submodule.subset_span ⟨_, ⟨e, SetLike.coe_mem _⟩, rfl⟩
    | add a b ha hb => exact Submodule.add_mem _ ha hb
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent F (μ '' S)
  have : Finite b := hbli.finite
  have : Fintype b := Fintype.ofFinite b
  choose g hgS hgv using fun v : b => hbS v.2
  choose d hd using hgS
  have hli : ∀ p : b → MvPolynomial σ A, ∑ j, φ (p j) * g j = 0 → ∀ j, p j = 0 := by
    intro p hp j
    have h1 : ∑ j, algebraMap (MvPolynomial σ A) F (p j) • (j : F ⊗[MvPolynomial σ A] H) = 0 := by
      have e : ∑ j, algebraMap (MvPolynomial σ A) F (p j) • (j : F ⊗[MvPolynomial σ A] H) =
          μ (∑ j, p j • g j) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [LinearMap.map_smul, hgv j, algebraMap_smul]
      rw [e]
      have e2 : ∑ j, p j • g j = ∑ j, φ (p j) * g j := rfl
      rw [e2, hp, map_zero]
    have h2 := (Fintype.linearIndependent_iff.mp hbli) _ h1 j
    exact IsFractionRing.injective (MvPolynomial σ A) F (by rw [h2, map_zero])
  have hli' : LinearIndependent (MvPowerSeries σ A) fun j : b => algebraMap H (coneCompletion 𝒜) (g j) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    exact coneDcPartsNdcp2_linearIndependent 𝒜 h𝒜 ψ hψ g d hd hli f hf
  have h1 := hli'.fintype_card_le_finrank
  rw [← finiteAlgebraRank_genericRank_eq_finrank] at h1
  refine le_trans ?_ h1
  have h2 : genericRank (MvPolynomial σ A) H = Module.finrank F (Submodule.span F b) := by
    rw [hbspan, hspan, finrank_top]; rfl
  rw [h2]
  refine (finrank_span_le_card (b : Set (F ⊗[MvPolynomial σ A] H))).trans ?_
  rw [Set.toFinset_card]

open scoped TensorProduct in
private theorem coneDcPartsNdcp2_charpoly (h𝒜 : IsConeCompletionData 𝒜 deg φ) [IsDomain A]
    [IsDomain (MvPowerSeries σ A)]
    (ψ : MvPowerSeries σ A →+* coneCompletion 𝒜)
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom)
    (hfin : ψ.Finite) :
    (letI := ψ.toAlgebra; letI := φ.toRingHom.toAlgebra;
      haveI : Module.Finite (MvPowerSeries σ A) (coneCompletion 𝒜) := hfin;
      haveI : Module.Finite (MvPolynomial σ A) H := h𝒜.finite;
      ∀ h : H, genericCharpoly (MvPowerSeries σ A) (coneCompletion 𝒜)
          (algebraMap H (coneCompletion 𝒜) h) =
        (genericCharpoly (MvPolynomial σ A) H h).map (coneFracMap σ A)) := by
  let := ψ.toAlgebra
  let := φ.toRingHom.toAlgebra
  have : Module.Finite (MvPowerSeries σ A) (coneCompletion 𝒜) := hfin
  have : Module.Finite (MvPolynomial σ A) H := h𝒜.finite
  intro h
  have hrank := coneDcPartsNdcp2_genericRank_le 𝒜 h𝒜 ψ hψ hfin
  have hspan := coneDcPartsNdcp2_mem_span 𝒜 h𝒜 ψ hψ hfin
  have halg : ∀ p : MvPolynomial σ A,
      algebraMap (MvPolynomial σ A) (MvPowerSeries σ A) p = (p : MvPowerSeries σ A) := fun p => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial σ A) (MvPowerSeries σ A)) := by
    intro p q hpq
    rw [halg, halg] at hpq
    exact MvPolynomial.coe_injective σ A hpq
  have hψp : ∀ p : MvPolynomial σ A, ψ (p : MvPowerSeries σ A) = algebraMap H _ (φ p) :=
    fun p => RingHom.congr_fun hψ p
  have : IsScalarTower (MvPolynomial σ A) (MvPowerSeries σ A) (coneCompletion 𝒜) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [halg]
      exact (hψp p).symm
  let ι : H →ₗ[MvPolynomial σ A] coneCompletion 𝒜 :=
    { toFun := algebraMap H (coneCompletion 𝒜)
      map_add' := map_add _
      map_smul' := fun p x => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl }
  let Θ := ι.liftBaseChange (MvPowerSeries σ A)
  have hΘ : ∀ (f : MvPowerSeries σ A) (x : H),
      Θ (f ⊗ₜ[MvPolynomial σ A] x) = ψ f * algebraMap H _ x := fun f x => rfl
  have hΘmul : ∀ v, Θ (((1 : MvPowerSeries σ A) ⊗ₜ[MvPolynomial σ A] h) * v) =
      algebraMap H _ h * Θ v := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | tmul f x =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hΘ, hΘ, map_mul]
      ring
    | add a c ha hc => rw [mul_add, map_add, map_add, ha, hc, mul_add]
  have hΘsurj : Function.Surjective Θ := by
    intro z
    have hz := hspan z
    have hle : Submodule.span (MvPowerSeries σ A) (Set.range (algebraMap H (coneCompletion 𝒜))) ≤
        LinearMap.range Θ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ x, by rw [hΘ, map_one, one_mul]⟩
    exact hle hz
  let K' := FractionRing (MvPowerSeries σ A)
  let ΘK := Θ.baseChange K'
  have hsurj : Function.Surjective ΘK := by
    have : (ΘK : _ → _) = Θ.lTensor K' := LinearMap.baseChange_eq_ltensor Θ
    rw [this]
    exact LinearMap.lTensor_surjective K' hΘsurj
  have hfr1 : Module.finrank K' (K' ⊗[MvPowerSeries σ A]
      (MvPowerSeries σ A ⊗[MvPolynomial σ A] H)) = genericRank (MvPolynomial σ A) H :=
    genericRank_baseChange hinj
  have hfr2 : Module.finrank K' (K' ⊗[MvPowerSeries σ A] coneCompletion 𝒜) =
      genericRank (MvPowerSeries σ A) (coneCompletion 𝒜) := rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker ΘK
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  have hinjK : Function.Injective ΘK := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  let e := LinearEquiv.ofBijective ΘK ⟨hinjK, hsurj⟩
  have hconj : e.conj (Algebra.lmul K' (K' ⊗[MvPowerSeries σ A]
      (MvPowerSeries σ A ⊗[MvPolynomial σ A] H))
        ((1 : K') ⊗ₜ[MvPowerSeries σ A] ((1 : MvPowerSeries σ A) ⊗ₜ[MvPolynomial σ A] h))) =
      Algebra.lmul K' (K' ⊗[MvPowerSeries σ A] coneCompletion 𝒜)
        ((1 : K') ⊗ₜ[MvPowerSeries σ A] algebraMap H (coneCompletion 𝒜) h) := by
    apply LinearMap.ext
    intro y
    rw [LinearEquiv.conj_apply_apply]
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.symm_apply_apply]
    change ΘK (((1 : K') ⊗ₜ[MvPowerSeries σ A] ((1 : MvPowerSeries σ A) ⊗ₜ[MvPolynomial σ A] h)) * x) =
      ((1 : K') ⊗ₜ[MvPowerSeries σ A] algebraMap H (coneCompletion 𝒜) h) * ΘK x
    induction x using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | tmul k v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [ΘK, LinearMap.baseChange_tmul]
      rw [hΘmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add a c ha hc => rw [mul_add, map_add, map_add, ha, hc, mul_add]
  have step : genericCharpoly (MvPowerSeries σ A) (coneCompletion 𝒜)
      (algebraMap H (coneCompletion 𝒜) h) = genericCharpoly (MvPowerSeries σ A)
        (MvPowerSeries σ A ⊗[MvPolynomial σ A] H) ((1 : MvPowerSeries σ A) ⊗ₜ[MvPolynomial σ A] h) := by
    unfold genericCharpoly
    rw [← hconj, LinearEquiv.charpoly_conj]
  rw [step, genericCharpoly_baseChange hinj h]
  congr 1

theorem coneCompletion_baseChange (h𝒜 : IsConeCompletionData 𝒜 deg φ) [IsDomain A]
    [IsDomain (MvPowerSeries σ A)] [IsLocalRing (coneCompletion 𝒜)]
    (ψ : MvPowerSeries σ A →+* coneCompletion 𝒜)
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap H (coneCompletion 𝒜)).comp φ.toRingHom)
    (hfin : ψ.Finite) :
    (∀ z : coneCompletion 𝒜, ∃ c : A,
      z - algebraMap H (coneCompletion 𝒜) (algebraMap A H c) ∈ maximalIdeal (coneCompletion 𝒜)) ∧
    (∀ c : A, algebraMap H (coneCompletion 𝒜) (algebraMap A H c) ∈ maximalIdeal (coneCompletion 𝒜) ↔
      c ∈ maximalIdeal A) ∧
    (∀ (k : ℕ) (h : H), 0 < k → h ∈ 𝒜 k →
      algebraMap H (coneCompletion 𝒜) h ∈ maximalIdeal (coneCompletion 𝒜)) ∧
    (letI := ψ.toModule; ∀ z : coneCompletion 𝒜, z ∈ Submodule.span (MvPowerSeries σ A)
        (Set.range (algebraMap H (coneCompletion 𝒜)))) ∧
    (letI := ψ.toAlgebra; letI := φ.toRingHom.toAlgebra;
      haveI : Module.Finite (MvPowerSeries σ A) (coneCompletion 𝒜) := hfin;
      haveI : Module.Finite (MvPolynomial σ A) H := h𝒜.finite;
      ∀ h : H, genericCharpoly (MvPowerSeries σ A) (coneCompletion 𝒜)
          (algebraMap H (coneCompletion 𝒜) h) =
        (genericCharpoly (MvPolynomial σ A) H h).map (coneFracMap σ A)) :=
  ⟨coneDcPartsNdcp2_residue 𝒜 h𝒜, coneDcPartsNdcp2_residue_mem 𝒜 ψ hψ hfin,
    fun k h hk hh => coneDcPartsNdcp2_homogeneous_mem 𝒜 k h hk hh,
    coneDcPartsNdcp2_mem_span 𝒜 h𝒜 ψ hψ hfin, coneDcPartsNdcp2_charpoly 𝒜 h𝒜 ψ hψ hfin⟩

end BaseChange

section Cone

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

def logGrRedBaseMap : logConeBase x Y e N nY nE →+* logGrRed x Y e N nY nE :=
  (logGrRedMk x Y e N nY nE).comp (RingHom.kerLift (algebraMap D (logGr x Y e N nY nE)))

instance logGrRedBaseAlgebra : Algebra (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) :=
  (logGrRedBaseMap x Y e N nY nE).toAlgebra

def logGrRedGrading (k : ℕ) : Submodule (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) :=
  Submodule.span (logConeBase x Y e N nY nE)
    {z | ∃ (h : D) (b : logVertexAlgebra x Y e N nY nE),
      (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) h ∧
        z = logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b)}

private def coneDcPartsDcp1Deg : (Fin 1 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0

private def coneDcPartsDcp1Grade (j : ℤ) : Submodule D (logVertexAlgebra x Y e N nY nE) :=
  (AddMonoidAlgebra.gradeBy D (⇑coneDcPartsDcp1Deg) j).comap
    (logVertexAlgebra x Y e N nY nE).val.toLinearMap

private theorem coneDcPartsDcp1_single_mem {b : logVertexAlgebra x Y e N nY nE} {l : Fin 1 → ℤ}
    {c : D} (hb : (b : Laurent D 1) = AddMonoidAlgebra.single l c) :
    b ∈ coneDcPartsDcp1Grade x Y e N nY nE (l 0) := by
  show (b : Laurent D 1) ∈ AddMonoidAlgebra.gradeBy D (⇑coneDcPartsDcp1Deg) (l 0)
  rw [hb]
  exact AddMonoidAlgebra.single_mem_gradeBy _ l c

private theorem coneDcPartsDcp1_eq_single {j : ℤ} {b : logVertexAlgebra x Y e N nY nE}
    (hb : b ∈ coneDcPartsDcp1Grade x Y e N nY nE j) :
    (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => j) ((b : Laurent D 1).coeff (fun _ => j)) := by
  have hb' : ∀ l, l ∈ (b : Laurent D 1).coeff.support → coneDcPartsDcp1Deg l = j := hb
  apply AddMonoidAlgebra.ext
  ext l
  rw [AddMonoidAlgebra.coeff_single]
  by_cases hl : l = fun _ => j
  · subst hl
    simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hl)]
    by_contra h
    refine hl (funext fun i => ?_)
    fin_cases i
    simpa [coneDcPartsDcp1Deg] using hb' l (Finsupp.mem_support_iff.2 h)

private theorem coneDcPartsDcp1_gradedMonoid :
    SetLike.GradedMonoid (coneDcPartsDcp1Grade x Y e N nY nE) where
  one_mem := by
    show ((1 : logVertexAlgebra x Y e N nY nE) : Laurent D 1) ∈
      AddMonoidAlgebra.gradeBy D (⇑coneDcPartsDcp1Deg) 0
    exact SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy D (⇑coneDcPartsDcp1Deg))
  mul_mem := fun i j gi gj hi hj => by
    show ((gi * gj : logVertexAlgebra x Y e N nY nE) : Laurent D 1) ∈
      AddMonoidAlgebra.gradeBy D (⇑coneDcPartsDcp1Deg) (i + j)
    exact SetLike.mul_mem_graded (A := AddMonoidAlgebra.gradeBy D (⇑coneDcPartsDcp1Deg)) hi hj

private theorem coneDcPartsDcp1_closure_single {y : Laurent D 1}
    (hy : y ∈ Submonoid.closure ({Laurent.tau 0} ∪
      Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (e j)))) :
    ∃ (l : Fin 1 → ℤ) (c : D), y = AddMonoidAlgebra.single l c := by
  induction hy using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  | one => exact ⟨0, 1, AddMonoidAlgebra.one_def⟩
  | mul y z _ _ hy hz =>
    obtain ⟨l, c, rfl⟩ := hy
    obtain ⟨l', c', rfl⟩ := hz
    exact ⟨l + l', c * c', AddMonoidAlgebra.single_mul_single _ _ _ _⟩

private theorem coneDcPartsDcp1_iSup :
    iSup (coneDcPartsDcp1Grade x Y e N nY nE) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨b, hb⟩ -
  have hb' := hb
  unfold logVertexAlgebra at hb'
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hb'
  suffices H : ∃ h : b ∈ logVertexAlgebra x Y e N nY nE,
      (⟨b, h⟩ : logVertexAlgebra x Y e N nY nE) ∈ iSup (coneDcPartsDcp1Grade x Y e N nY nE) by
    obtain ⟨_, h⟩ := H
    exact h
  clear hb
  induction hb' using Submodule.span_induction with
  | mem y hy =>
    have hyS : y ∈ logVertexAlgebra x Y e N nY nE :=
      (Submonoid.closure_le.2 (Algebra.subset_adjoin (R := D))) hy
    obtain ⟨l, c, hlc⟩ := coneDcPartsDcp1_closure_single x Y e N nY nE hy
    exact ⟨hyS, Submodule.mem_iSup_of_mem (l 0)
      (coneDcPartsDcp1_single_mem x Y e N nY nE (b := ⟨y, hyS⟩) hlc)⟩
  | zero => exact ⟨zero_mem _, zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    exact ⟨add_mem hy1 hz1, add_mem hy2 hz2⟩
  | smul r y _ hy =>
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨Subalgebra.smul_mem _ hy1 r, Submodule.smul_mem _ r hy2⟩

private theorem coneDcPartsDcp1_indep :
    iSupIndep (coneDcPartsDcp1Grade x Y e N nY nE) := by
  have hL := (DirectSum.Decomposition.isInternal
    (AddMonoidAlgebra.gradeBy D (⇑(coneDcPartsDcp1Deg)))).submodule_iSupIndep
  refine fun j => Submodule.disjoint_def.2 fun y hy1 hy2 => ?_
  have hle : (⨆ k, ⨆ (_ : k ≠ j), coneDcPartsDcp1Grade x Y e N nY nE k) ≤
      (⨆ k, ⨆ (_ : k ≠ j), AddMonoidAlgebra.gradeBy D (⇑(coneDcPartsDcp1Deg)) k).comap
        (logVertexAlgebra x Y e N nY nE).val.toLinearMap :=
    iSup₂_le fun k hk => Submodule.comap_mono
      (le_iSup₂ (f := fun k (_ : k ≠ j) => AddMonoidAlgebra.gradeBy D (⇑(coneDcPartsDcp1Deg)) k) k hk)
  exact Subtype.ext (Submodule.disjoint_def.1 (hL j) (y : Laurent D 1) hy1 (hle hy2))

@[instance_reducible]
private def coneDcPartsDcp1GradedRing : GradedRing (coneDcPartsDcp1Grade x Y e N nY nE) :=
  haveI := coneDcPartsDcp1_gradedMonoid x Y e N nY nE
  { ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨coneDcPartsDcp1_indep x Y e N nY nE, coneDcPartsDcp1_iSup x Y e N nY nE⟩).chooseDecomposition with }

private theorem coneDcPartsDcp1_T_mem :
    logVertexT x Y e N nY nE ∈ coneDcPartsDcp1Grade x Y e N nY nE 1 := by
  have := coneDcPartsDcp1_single_mem x Y e N nY nE (b := logVertexT x Y e N nY nE)
    (l := Pi.single 0 1) (c := 1) rfl
  simpa using this

private theorem coneDcPartsDcp1_pos_mem {j : ℤ} (hj : 0 < j) {b : logVertexAlgebra x Y e N nY nE}
    (hb : b ∈ coneDcPartsDcp1Grade x Y e N nY nE j) :
    b ∈ Ideal.span {logVertexT x Y e N nY nE} := by
  have hb' := coneDcPartsDcp1_eq_single x Y e N nY nE hb
  set c := (b : Laurent D 1).coeff (fun _ => j) with hc
  have hbT : b = logVertexT x Y e N nY nE ^ j.toNat *
      algebraMap D (logVertexAlgebra x Y e N nY nE) c := by
    apply Subtype.ext
    rw [hb', Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
    simp only [logVertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
      one_pow, one_mul, Algebra.algebraMap_self, RingHom.id_apply, add_zero]
    congr 1
    funext i
    fin_cases i
    simp [Int.toNat_of_nonneg hj.le]
  rw [hbT]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (by omega))

private theorem coneDcPartsDcp1_cl_eq_zero (b : logVertexAlgebra x Y e N nY nE) :
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) = 0 ↔
      b ∈ (Ideal.span {logVertexT x Y e N nY nE}).radical := by
  have h1 : ∀ z : logGr x Y e N nY nE, logGrRedMk x Y e N nY nE z = 0 ↔
      z ∈ nilradical (logGr x Y e N nY nE) := fun z => Ideal.Quotient.eq_zero_iff_mem
  rw [h1, mem_nilradical]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

private theorem coneDcPartsDcp1_mem_iff (k : ℕ) (z : logGrRed x Y e N nY nE) :
    z ∈ logGrRedGrading x Y e N nY nE k ↔ ∃ b ∈ coneDcPartsDcp1Grade x Y e N nY nE (-(k : ℤ)),
      logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) = z := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, b, hb, rfl⟩ := hz
      exact ⟨b, coneDcPartsDcp1_single_mem x Y e N nY nE hb, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨b₁, hb₁, rfl⟩ := h₁
      obtain ⟨b₂, hb₂, rfl⟩ := h₂
      exact ⟨b₁ + b₂, add_mem hb₁ hb₂, by simp only [RingHom.map_add]⟩
    | smul r z _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨algebraMap D (logVertexAlgebra x Y e N nY nE) d * b, ?_, ?_⟩
      · rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ d hb
      · rw [Algebra.smul_def, map_mul, map_mul]
        congr 1
  · rintro ⟨b, hb, rfl⟩
    exact Submodule.subset_span ⟨_, b, coneDcPartsDcp1_eq_single x Y e N nY nE hb, rfl⟩

private theorem coneDcPartsDcp1_gradedMonoidRed :
    SetLike.GradedMonoid (logGrRedGrading x Y e N nY nE) where
  one_mem := by
    have := coneDcPartsDcp1_gradedMonoid x Y e N nY nE
    refine (coneDcPartsDcp1_mem_iff x Y e N nY nE 0 1).2 ⟨1, ?_, map_one _⟩
    simpa using SetLike.one_mem_graded (coneDcPartsDcp1Grade x Y e N nY nE)
  mul_mem := fun i j gi gj hi hj => by
    have := coneDcPartsDcp1_gradedMonoid x Y e N nY nE
    obtain ⟨b₁, hb₁, rfl⟩ := (coneDcPartsDcp1_mem_iff x Y e N nY nE i _).1 hi
    obtain ⟨b₂, hb₂, rfl⟩ := (coneDcPartsDcp1_mem_iff x Y e N nY nE j _).1 hj
    refine (coneDcPartsDcp1_mem_iff x Y e N nY nE (i + j) _).2 ⟨b₁ * b₂, ?_, by simp⟩
    have := SetLike.mul_mem_graded hb₁ hb₂
    rwa [← neg_add, ← Nat.cast_add] at this

private theorem coneDcPartsDcp1_iSupRed :
    iSup (logGrRedGrading x Y e N nY nE) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨g, rfl⟩ : ∃ g, logGrRedMk x Y e N nY nE g = z := Ideal.Quotient.mk_surjective z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hb : b ∈ iSup (coneDcPartsDcp1Grade x Y e N nY nE) := by
    rw [coneDcPartsDcp1_iSup]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun b =>
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) ∈ iSup (logGrRedGrading x Y e N nY nE)) hb
    (fun j b hb => ?_) (by simp) (fun b₁ b₂ h₁ h₂ => ?_)
  · rcases le_or_gt j 0 with hj | hj
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -(k : ℤ) := ⟨(-j).toNat, by omega⟩
      exact Submodule.mem_iSup_of_mem k ((coneDcPartsDcp1_mem_iff x Y e N nY nE k _).2 ⟨b, hb, rfl⟩)
    · have h0 : logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) = 0 :=
        (coneDcPartsDcp1_cl_eq_zero x Y e N nY nE b).2
          (Ideal.le_radical (coneDcPartsDcp1_pos_mem x Y e N nY nE hj hb))
      rw [h0]
      exact zero_mem _
  · rw [RingHom.map_add, RingHom.map_add]
    exact add_mem h₁ h₂

private theorem coneDcPartsDcp1_indepRed :
    iSupIndep (logGrRedGrading x Y e N nY nE) := by
  let _ := coneDcPartsDcp1GradedRing x Y e N nY nE
  have hJ : (Ideal.span {logVertexT x Y e N nY nE}).radical.IsHomogeneous
      (coneDcPartsDcp1Grade x Y e N nY nE) :=
    (Ideal.homogeneous_span _ _ (by
      rintro _ rfl
      exact ⟨1, coneDcPartsDcp1_T_mem x Y e N nY nE⟩)).radical
  refine fun k => Submodule.disjoint_def.2 fun z hz₁ hz₂ => ?_
  have key : ∀ z ∈ ⨆ k', ⨆ (_ : k' ≠ k), logGrRedGrading x Y e N nY nE k',
      ∃ b : logVertexAlgebra x Y e N nY nE, logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) = z ∧
        (DirectSum.decompose (coneDcPartsDcp1Grade x Y e N nY nE) b (-(k : ℤ)) :
          logVertexAlgebra x Y e N nY nE) = 0 := by
    intro z hz
    refine Submodule.iSup_induction _ (motive := fun z =>
      ∃ b : logVertexAlgebra x Y e N nY nE, logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) = z ∧
        (DirectSum.decompose (coneDcPartsDcp1Grade x Y e N nY nE) b (-(k : ℤ)) :
          logVertexAlgebra x Y e N nY nE) = 0) hz (fun k' z hz => ?_) ⟨0, by simp, by simp⟩
      (fun z₁ z₂ h₁ h₂ => ?_)
    · by_cases h : k' = k
      · subst h
        simp only [ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hz
        exact ⟨0, by simp [hz], by simp⟩
      · rw [iSup_pos h] at hz
        obtain ⟨b, hb, rfl⟩ := (coneDcPartsDcp1_mem_iff x Y e N nY nE k' _).1 hz
        exact ⟨b, rfl, DirectSum.decompose_of_mem_ne _ hb (by omega)⟩
    · obtain ⟨b₁, rfl, hb₁⟩ := h₁
      obtain ⟨b₂, rfl, hb₂⟩ := h₂
      refine ⟨b₁ + b₂, by simp only [RingHom.map_add], ?_⟩
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hb₁, hb₂, add_zero]
  obtain ⟨b₁, hb₁, rfl⟩ := (coneDcPartsDcp1_mem_iff x Y e N nY nE k _).1 hz₁
  obtain ⟨b₂, hb₂e, hb₂⟩ := key _ hz₂
  have hsub : b₁ - b₂ ∈ (Ideal.span {logVertexT x Y e N nY nE}).radical := by
    rw [← coneDcPartsDcp1_cl_eq_zero]
    let μ : logVertexAlgebra x Y e N nY nE →+* logGrRed x Y e N nY nE :=
      (logGrRedMk x Y e N nY nE).comp (Ideal.Quotient.mk _)
    change μ (b₁ - b₂) = 0
    exact (μ.map_sub b₁ b₂).trans (sub_eq_zero.mpr hb₂e.symm)
  have := hJ (-(k : ℤ)) hsub
  rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
    DirectSum.decompose_of_mem_same _ hb₁, hb₂, sub_zero] at this
  exact (coneDcPartsDcp1_cl_eq_zero x Y e N nY nE b₁).2 this

theorem logGrRedGrading_gradedAlgebra :
    Nonempty (GradedAlgebra (logGrRedGrading x Y e N nY nE)) := by
  have hint : DirectSum.IsInternal (logGrRedGrading x Y e N nY nE) :=
    @DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (logConeBase x Y e N nY nE)
      CommRing.toRing ℕ _ (logGrRed x Y e N nY nE) Ring.toAddCommGroup Algebra.toModule
      (logGrRedGrading x Y e N nY nE) (coneDcPartsDcp1_indepRed x Y e N nY nE)
      (coneDcPartsDcp1_iSupRed x Y e N nY nE)
  have := coneDcPartsDcp1_gradedMonoidRed x Y e N nY nE
  exact ⟨{ toDecomposition := hint.chooseDecomposition }⟩

noncomputable instance logGrRedGrading.gradedAlgebra :
    GradedAlgebra (logGrRedGrading x Y e N nY nE) :=
  (logGrRedGrading_gradedAlgebra x Y e N nY nE).some

def logConeDeg : LogConeVar a nE → ℕ
  | Sum.inl j => nY j
  | Sum.inr j => nE j.1

def logGrRedConeMap :
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →ₐ[logConeBase x Y e N nY nE]
      logGrRed x Y e N nY nE :=
  MvPolynomial.aeval fun v => logGrRedMk x Y e N nY nE (logConeGen x Y e N nY nE v)

private theorem coneDcPartsDcp1_coneMap_eq :
    (logGrRedConeMap x Y e N nY nE).toRingHom =
      (logGrRedMk x Y e N nY nE).comp (logConeMap x Y e N nY nE) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply, MvPolynomial.algHom_C,
      logConeMap, MvPolynomial.eval₂Hom_C]
    rfl
  · intro v
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply, logGrRedConeMap,
      MvPolynomial.aeval_X, logConeMap, MvPolynomial.eval₂Hom_X']

private theorem coneDcPartsDcp1_algebraMap_eq (d : D) :
    algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) (Ideal.Quotient.mk _ d) =
      logGrRedMk x Y e N nY nE
        (Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d)) := by
  show logGrRedMk x Y e N nY nE
    (RingHom.kerLift (algebraMap D (logGr x Y e N nY nE)) (Ideal.Quotient.mk _ d)) = _
  rw [RingHom.kerLift_mk, Ideal.Quotient.mk_algebraMap]

variable {x Y e N nY nE} {p₀ N₀ f : ℕ} {u : Fin f → D}

theorem logGrRed_isConeCompletionData [IsLocalRing D]
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    IsConeCompletionData (logGrRedGrading x Y e N nY nE) (logConeDeg nY nE)
        (logGrRedConeMap x Y e N nY nE) ∧
      Function.Surjective (MvPolynomial.eval₂Hom (logGrRedConeMap x Y e N nY nE).toRingHom
        fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) := by
  have hcm := coneDcPartsDcp1_coneMap_eq x Y e N nY nE
  have hprime : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime :=
    (logConeBase_equiv hS).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (j | j)
    · exact hS.nY_pos j
    · exact j.2
  · rintro (j | j)
    · exact Submodule.subset_span ⟨Y j, logVertexY x Y e N nY nE j, rfl, by
        rw [logGrRedConeMap, MvPolynomial.aeval_X]
        rfl⟩
    · exact Submodule.subset_span ⟨e j.1, logVertexE x Y e N nY nE j.1, rfl, by
        rw [logGrRedConeMap, MvPolynomial.aeval_X]
        rfl⟩
  · rw [hcm]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
      (logConeMap_finite hS)
  · show IsReduced (logGr x Y e N nY nE ⧸ nilradical (logGr x Y e N nY nE))
    exact (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  · intro h hh
    obtain ⟨b, hb, rfl⟩ := (coneDcPartsDcp1_mem_iff x Y e N nY nE 0 h).1 hh
    have hb' := coneDcPartsDcp1_eq_single x Y e N nY nE hb
    set c := (b : Laurent D 1).coeff (fun _ => -((0 : ℕ) : ℤ)) with hc
    have hbd : b = algebraMap D (logVertexAlgebra x Y e N nY nE) c := by
      apply Subtype.ext
      rw [hb', Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
    refine ⟨Ideal.Quotient.mk _ c, ?_⟩
    rw [coneDcPartsDcp1_algebraMap_eq, ← hbd]
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [coneDcPartsDcp1_algebraMap_eq, Ideal.Quotient.mk_algebraMap] at hc
    have hn : algebraMap D (logGr x Y e N nY nE) d ∈ nilradical (logGr x Y e N nY nE) :=
      Ideal.Quotient.eq_zero_iff_mem.1 hc
    obtain ⟨n, hn⟩ := mem_nilradical.1 hn
    rw [← map_pow] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hprime.mem_of_pow_mem n (RingHom.mem_ker.2 hn))
  · intro Q hQ
    rw [hcm, ← Ideal.comap_comap]
    apply logCone_minimalPrimes_comap hS
    have h : (nilradical (logGr x Y e N nY nE)).minimalPrimes = minimalPrimes (logGr x Y e N nY nE) := by
      rw [nilradical, Ideal.radical_minimalPrimes]
      rfl
    rw [← h, Ideal.minimalPrimes_eq_comap]
    exact ⟨Q, hQ, rfl⟩
  · intro z
    obtain ⟨g, rfl⟩ : ∃ g, logGrRedMk x Y e N nY nE g = z := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.Quotient.mk_surjective g
    have hD : ∀ d : D, ∃ q, MvPolynomial.eval₂Hom (logGrRedConeMap x Y e N nY nE).toRingHom
          (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) q =
        logGrRedMk x Y e N nY nE
          (Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d)) := fun d =>
      ⟨MvPolynomial.C (MvPolynomial.C (Ideal.Quotient.mk _ d)), by
        rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C,
          coneDcPartsDcp1_algebraMap_eq]⟩
    have hV : ∀ v, ∃ q, MvPolynomial.eval₂Hom (logGrRedConeMap x Y e N nY nE).toRingHom
          (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) q =
        logGrRedMk x Y e N nY nE (logConeGen x Y e N nY nE v) := fun v =>
      ⟨MvPolynomial.C (MvPolynomial.X v), by
        rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, logGrRedConeMap,
          MvPolynomial.aeval_X]⟩
    have hb' := hb
    unfold logVertexAlgebra at hb'
    refine Algebra.adjoin_induction (hx := hb') (p := fun y hy =>
      ∃ q, MvPolynomial.eval₂Hom (logGrRedConeMap x Y e N nY nE).toRingHom
          (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) q =
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (⟨y, hy⟩ : logVertexAlgebra x Y e N nY nE)))
      (fun y hy => ?_) (fun d => hD d) (fun y z hy hz h₁ h₂ => ?_) (fun y z hy hz h₁ h₂ => ?_)
    · rcases hy with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · refine ⟨0, ?_⟩
        rw [map_zero]
        have h0 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
            (logVertexT x Y e N nY nE) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        exact (congrArg (logGrRedMk x Y e N nY nE) h0).trans (map_zero _) |>.symm
      · exact ⟨MvPolynomial.X i, by rw [MvPolynomial.eval₂Hom_X']; rfl⟩
      · exact hV (Sum.inl j)
      · by_cases hj : 0 < nE j
        · exact hV (Sum.inr ⟨j, hj⟩)
        · have hj0 : nE j = 0 := by omega
          have he : (⟨Laurent.monomial (fun _ => -(nE j : ℤ)) (e j), Algebra.subset_adjoin
              (Or.inr ⟨j, rfl⟩)⟩ : logVertexAlgebra x Y e N nY nE) =
              algebraMap D (logVertexAlgebra x Y e N nY nE) (e j) := by
            apply Subtype.ext
            rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
              Algebra.algebraMap_self, RingHom.id_apply]
            simp only [Laurent.monomial, hj0]
            congr 1
          rw [he]
          exact hD (e j)
    · obtain ⟨q₁, hq₁⟩ := h₁
      obtain ⟨q₂, hq₂⟩ := h₂
      refine ⟨q₁ + q₂, ?_⟩
      have : (⟨y + z, add_mem hy hz⟩ : logVertexAlgebra x Y e N nY nE) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [this, RingHom.map_add, RingHom.map_add, RingHom.map_add, hq₁, hq₂]
    · obtain ⟨q₁, hq₁⟩ := h₁
      obtain ⟨q₂, hq₂⟩ := h₂
      refine ⟨q₁ * q₂, ?_⟩
      have : (⟨y * z, mul_mem hy hz⟩ : logVertexAlgebra x Y e N nY nE) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [this, map_mul, map_mul, map_mul, hq₁, hq₂]

end Cone

section Split

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

private theorem coneDcPartsP3_sub_C_mem_fin {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (F : MvPowerSeries (Fin n) R),
      F - MvPowerSeries.C (MvPowerSeries.constantCoeff F) ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R))
  | 0, F => by
    have h0 : F - MvPowerSeries.C (MvPowerSeries.constantCoeff F) = 0 := by
      ext b
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      simp
    rw [h0]
    exact Ideal.zero_mem _
  | n + 1, F => by
    set E := MvPowerSeries.finSuccEquiv R n with hE
    set G := E F with hG
    set q := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) G with hq
    set c := PowerSeries.constantCoeff G with hc
    have hGq : G = PowerSeries.X * q + PowerSeries.C c := PowerSeries.eq_X_mul_shift_add_const G
    set ι : MvPowerSeries (Fin n) R →+* MvPowerSeries (Fin (n + 1)) R :=
      E.symm.toRingHom.comp PowerSeries.C with hι
    have hιC : ∀ r : R, ι (MvPowerSeries.C r) = MvPowerSeries.C r := fun r =>
      RingHom.congr_fun (MvPowerSeries.finSuccEquiv_comp_C (R := R) (n := n)) r
    have hιX : ∀ j : Fin n, ι (MvPowerSeries.X j) = MvPowerSeries.X j.succ := by
      intro j
      change E.symm (PowerSeries.C (MvPowerSeries.X j)) = MvPowerSeries.X j.succ
      rw [AlgEquiv.symm_apply_eq]
      exact (MvPowerSeries.finSuccEquiv_X_succ j).symm
    have hX0 : E.symm PowerSeries.X = MvPowerSeries.X 0 := by
      rw [AlgEquiv.symm_apply_eq]
      exact MvPowerSeries.finSuccEquiv_X_zero.symm
    have hcc : MvPowerSeries.constantCoeff F = MvPowerSeries.constantCoeff c := by
      have h := MvPowerSeries.coeff_coeff_finSuccEquiv (R := R) F (k := 0) (x := 0)
      rw [Finsupp.cons_zero_zero] at h
      simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
      exact h.symm
    have hF : F = MvPowerSeries.X 0 * E.symm q + ι c := by
      have h1 : F = E.symm G := (E.symm_apply_apply F).symm
      rw [h1, hGq, map_add, map_mul, hX0]
      rfl
    have ih := coneDcPartsP3_sub_C_mem_fin n c
    have hmap : ι (c - MvPowerSeries.C (MvPowerSeries.constantCoeff c)) ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R)) := by
      have h1 := Ideal.mem_map_of_mem ι ih
      rw [Ideal.map_span] at h1
      refine Ideal.span_mono ?_ h1
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.succ, (hιX j).symm⟩
    rw [map_sub, hιC] at hmap
    have hX : MvPowerSeries.X 0 * E.symm q ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R)) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
    have h2 : F - MvPowerSeries.C (MvPowerSeries.constantCoeff F) =
        MvPowerSeries.X 0 * E.symm q + (ι c - MvPowerSeries.C (MvPowerSeries.constantCoeff c)) := by
      rw [hcc]
      nth_rewrite 1 [hF]
      ring
    rw [h2]
    exact Ideal.add_mem _ hX hmap

private theorem coneDcPartsP3_sub_C_mem {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (F : MvPowerSeries σ R) :
    F - MvPowerSeries.C (MvPowerSeries.constantCoeff F) ∈
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) := by
  set ε := Fintype.equivFin σ with hε
  set G := MvPowerSeries.rename (R := R) ⇑ε F with hG
  have h := coneDcPartsP3_sub_C_mem_fin (R := R) (Fintype.card σ) G
  have hF : MvPowerSeries.rename (R := R) ⇑ε.symm G = F := by
    exact (MvPowerSeries.renameEquiv R ε).symm_apply_apply F
  have hc : MvPowerSeries.constantCoeff G = MvPowerSeries.constantCoeff F := by
    rw [hG, MvPowerSeries.constantCoeff_rename]
  have h1 := Ideal.mem_map_of_mem (MvPowerSeries.rename (R := R) ⇑ε.symm) h
  rw [Ideal.map_span, map_sub, MvPowerSeries.rename_C, hF, hc] at h1
  refine Ideal.span_mono ?_ h1
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨ε.symm i, (MvPowerSeries.rename_X _ i).symm⟩

private theorem coneDcPartsP3_pow_sup_le {R : Type*} [CommRing R] {K M A B : Ideal R}
    (hA : A ≤ M) (hB : B ≤ M) {p q : ℕ} (hAp : A ^ (p + 1) ≤ K * M ^ p)
    (hBq : B ^ (q + 1) ≤ K * M ^ q) : (A ⊔ B) ^ (p + q + 1) ≤ K * M ^ (p + q) := by
  rw [← Submodule.add_eq_sup, add_pow]
  refine Finset.sum_induction _ (· ≤ K * M ^ (p + q))
    (fun I J hI hJ => by rw [Submodule.add_eq_sup]; exact sup_le hI hJ) bot_le ?_
  intro i hi
  have hi' : i ≤ p + q + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine le_trans (le_of_le_of_eq (Ideal.mul_mono_right le_top) (Ideal.mul_top _)) ?_
  rcases le_or_gt (p + 1) i with hpi | hpi
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpi
    have h1 : A ^ (p + 1 + r) ≤ K * M ^ p * M ^ r := by
      rw [pow_add]
      exact Ideal.mul_mono hAp (Ideal.pow_right_mono hA r)
    have h2 := Ideal.mul_mono h1 (Ideal.pow_right_mono hB (p + q + 1 - (p + 1 + r)))
    refine le_trans h2 (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  · have hq : q + 1 ≤ p + q + 1 - i := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
    have h1 : B ^ (p + q + 1 - i) ≤ K * M ^ q * M ^ r := by
      rw [hr, pow_add]
      exact Ideal.mul_mono hBq (Ideal.pow_right_mono hB r)
    have h2 := Ideal.mul_mono (Ideal.pow_right_mono hA i) h1
    refine le_trans h2 (le_of_eq ?_)
    rw [mul_comm (M ^ i), mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega

private theorem coneDcPartsP3_span_pow_le {R : Type*} [CommRing R] {K M : Ideal R} {ι : Type*}
    (z : ι → R) (k : ι → ℕ) (S : Finset ι) (hz : ∀ i ∈ S, z i ∈ M)
    (hk : ∀ i ∈ S, z i ^ (k i + 1) ∈ K * M ^ k i) :
    ∃ p, Ideal.span (z '' (S : Set ι)) ^ (p + 1) ≤ K * M ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i S hi ih =>
    obtain ⟨p, hp⟩ := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
      (fun j hj => hk j (Finset.mem_insert_of_mem hj))
    refine ⟨k i + p, ?_⟩
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    refine coneDcPartsP3_pow_sup_le ?_ ?_ ?_ hp
    · exact (Ideal.span_singleton_le_iff_mem _).2 (hz i (Finset.mem_insert_self i S))
    · rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact hz j (Finset.mem_insert_of_mem hj)
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hk i (Finset.mem_insert_self i S)

private theorem coneDcPartsP3_reduction_of {R : Type*} [CommRing R] {K M : Ideal R} {ι : Type*}
    [Fintype ι] (z : ι → R) (hM : M = K ⊔ Ideal.span (Set.range z))
    (hz : ∀ i, ∃ k, z i ^ (k + 1) ∈ K * M ^ k) : ∃ p, M ^ (p + 1) = K * M ^ p := by
  choose k hk using hz
  have hKM : K ≤ M := hM ▸ le_sup_left
  have hzM : ∀ i, z i ∈ M := fun i => hM ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := coneDcPartsP3_span_pow_le z k Finset.univ (fun i _ => hzM i)
    (fun i _ => hk i)
  rw [Finset.coe_univ, Set.image_univ] at hp
  have hK : K ^ (0 + 1) ≤ K * M ^ 0 := by simp
  have h := coneDcPartsP3_pow_sup_le hKM (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hzM i))
    hK hp
  rw [← hM, zero_add] at h
  refine ⟨p, le_antisymm h ?_⟩
  rw [pow_succ']
  exact Ideal.mul_mono_left hKM

private theorem coneDcPartsP3_map_monomialIdeal {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (z : Fin n → R) (nn : Fin n → ℕ) (k : ℕ) :
    Ideal.map φ (valuativeMonomialIdeal z nn k) ≤ valuativeMonomialIdeal (fun i => φ (z i)) nn k := by
  rw [valuativeMonomialIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨β, hβ, by simp only [map_prod, map_pow]⟩

private theorem coneDcPartsP3_monomialIdeal_le_span {R : Type*} [CommRing R] {n : ℕ}
    (z : Fin n → R) (nn : Fin n → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    valuativeMonomialIdeal z nn k ≤ Ideal.span (Set.range z) := by
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  have hpos : 0 < ∑ i, nn i * β i := lt_of_lt_of_le hk hβ
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hβi : β i ≠ 0 := fun h => hi (by rw [h, mul_zero])
  have hdvd : z i ∣ ∏ j, z j ^ β j :=
    (dvd_pow_self (z i) hβi).trans (Finset.dvd_prod_of_mem (fun j => z j ^ β j) (Finset.mem_univ i))
  exact Ideal.mem_of_dvd _ hdvd (Ideal.subset_span ⟨i, rfl⟩)

private theorem coneDcPartsP3_monomialIdeal_le_pow {R : Type*} [CommRing R] {n : ℕ}
    (z : Fin n → R) (nn : Fin n → ℕ) {N : ℕ} (hNpos : 0 < N) (hN : ∀ i, nn i ≤ N) (l : ℕ) :
    valuativeMonomialIdeal z nn (l * N) ≤ Ideal.span (Set.range z) ^ l := by
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  have hsum : l * N ≤ (∑ i, β i) * N := by
    refine hβ.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by rw [mul_comm]; exact Nat.mul_le_mul_left (β i) (hN i)
  have hprod : ∏ i, z i ^ β i ∈ Ideal.span (Set.range z) ^ (∑ i, β i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Ideal.pow_le_pow_right (Nat.le_of_mul_le_mul_right hsum hNpos) hprod

private theorem coneDcPartsP3_pad {R : Type*} [CommRing R] {y : R} {m M : ℕ} (hmM : m ≤ M)
    {c : ℕ → R} (heq : y ^ m + ∑ l ∈ Finset.Icc 1 m, c l * y ^ (m - l) = 0) :
    y ^ M + ∑ l ∈ Finset.Icc 1 M, (if l ≤ m then c l else 0) * y ^ (M - l) = 0 := by
  have hsum : ∑ l ∈ Finset.Icc 1 M, (if l ≤ m then c l else 0) * y ^ (M - l) =
      ∑ l ∈ Finset.Icc 1 m, y ^ (M - m) * (c l * y ^ (m - l)) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hmM)
      (f := fun l => (if l ≤ m then c l else 0) * y ^ (M - l))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hlm := (Finset.mem_Icc.1 hl).2
      rw [if_pos hlm, mul_left_comm, ← pow_add]
      congr 2
      omega
    · intro l hl hl'
      have : ¬ l ≤ m := fun h => hl' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hl).1, h⟩)
      rw [if_neg this, zero_mul]
  rw [hsum, ← Finset.mul_sum, show y ^ M = y ^ (M - m) * y ^ m by rw [← pow_add]; congr 1; omega,
    ← mul_add, heq, mul_zero]

private def coneDcPartsP3MapEquiv {σ A B : Type*} [CommRing A] [CommRing B] (θ : A ≃+* B) :
    MvPowerSeries σ A ≃+* MvPowerSeries σ B where
  toFun := MvPowerSeries.map (θ : A →+* B)
  invFun := MvPowerSeries.map (θ.symm : B →+* A)
  left_inv F := by ext n; simp
  right_inv F := by ext n; simp
  map_mul' := map_mul _
  map_add' := map_add _

private def coneDcPartsP3Ideal {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (k : ℕ) :
    Ideal (logGr x Y e N nY nE) :=
  Ideal.span {z | ∃ β : Fin a → ℕ, k ≤ ∑ j, nY j * β j ∧
      z = ∏ j, Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexY x Y e N nY nE j) ^ β j} ⊔
    Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (logVertexE x Y e N nY nE j))

private theorem coneDcPartsP3_gen_coe {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (i : Fin (a + s)) :
    ((Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i :
      logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ : Fin 1 => -((Fin.append nY nE i : ℕ) : ℤ)) (Fin.append Y e i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; rfl
  · simp only [Fin.append_right]; rfl

private theorem coneDcPartsP3_prod_mem {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (k : ℕ)
    (β : Fin (a + s) → ℕ) (hβ : k ≤ ∑ i, Fin.append nY nE i * β i) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i) ∈
      coneDcPartsP3Ideal x Y e N nY nE k := by
  classical
  rw [map_prod, Fin.prod_univ_add]
  simp only [map_pow, Fin.append_left, Fin.append_right]
  by_cases hE : ∀ j : Fin s, β (Fin.natAdd a j) = 0
  · have h1 : ∏ j : Fin s, Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexE x Y e N nY nE j) ^ β (Fin.natAdd a j) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [hE j, pow_zero]
    rw [h1, mul_one]
    refine Ideal.mem_sup_left (Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), ?_, rfl⟩)
    rw [Fin.sum_univ_add] at hβ
    simp only [Fin.append_left, Fin.append_right, hE, mul_zero, Finset.sum_const_zero,
      add_zero] at hβ
    exact hβ
  · simp only [not_forall] at hE
    obtain ⟨j, hj⟩ := hE
    refine Ideal.mul_mem_left _ _ (Ideal.mem_sup_right ?_)
    have hdvd : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexE x Y e N nY nE j) ∣ ∏ j : Fin s, Ideal.Quotient.mk
          (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j) ^ β (Fin.natAdd a j) :=
      (dvd_pow_self _ hj).trans (Finset.dvd_prod_of_mem
        (fun j => Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
          (logVertexE x Y e N nY nE j) ^ β (Fin.natAdd a j)) (Finset.mem_univ j))
    exact Ideal.mem_of_dvd _ hdvd (Ideal.subset_span ⟨j, rfl⟩)

private theorem coneDcPartsP3_monomial_mem {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (k : ℕ) (c : D)
    (hc : c ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) k) :
    ∃ b : logVertexAlgebra x Y e N nY nE,
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ : Fin 1 => -(k : ℤ)) c ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈
        coneDcPartsP3Ideal x Y e N nY nE k := by
  classical
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    refine ⟨logVertexT x Y e N nY nE ^ (∑ i, Fin.append nY nE i * β i - k) *
      ∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i, ?_, ?_⟩
    · have hprod : ((∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i :
          logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          ∏ i, (AddMonoidAlgebra.single (fun _ : Fin 1 => -((Fin.append nY nE i : ℕ) : ℤ))
            (Fin.append Y e i)) ^ β i := by
        rw [SubmonoidClass.coe_finsetProd]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [SubmonoidClass.coe_pow, coneDcPartsP3_gen_coe]
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hprod]
      show (AddMonoidAlgebra.single (Pi.single 0 1) 1 : Laurent D 1) ^ _ * _ = _
      simp only [AddMonoidAlgebra.single_pow]
      rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
      congr 1
      funext t
      fin_cases t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [if_pos (Subsingleton.elim _ _)]
      simp only [nsmul_eq_mul, mul_one, mul_neg, Finset.sum_neg_distrib]
      rw [Nat.cast_sub hβ, Nat.cast_sum]
      simp only [Nat.cast_mul]
      have hcomm : ∑ i, ((Fin.append nY nE i : ℕ) : ℤ) * (β i : ℤ) =
          ∑ i, (β i : ℤ) * ((Fin.append nY nE i : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      ring
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ (coneDcPartsP3_prod_mem x Y e N nY nE k β hβ)
  | zero =>
    refine ⟨0, ?_, by rw [map_zero]; exact zero_mem _⟩
    rw [ZeroMemClass.coe_zero, AddMonoidAlgebra.single_zero]
  | add y z _ _ hy hz =>
    obtain ⟨b₁, h₁, r₁⟩ := hy
    obtain ⟨b₂, h₂, r₂⟩ := hz
    refine ⟨b₁ + b₂, ?_, by rw [map_add]; exact add_mem r₁ r₂⟩
    rw [Subalgebra.coe_add, h₁, h₂, AddMonoidAlgebra.single_add]
  | smul d y _ hy =>
    obtain ⟨b, h, r⟩ := hy
    refine ⟨algebraMap D _ d * b, ?_, ?_⟩
    · rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, smul_eq_mul,
        AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add]
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ r

private theorem coneDcPartsP3_exp (M l N : ℕ) (hl : l ≤ M) :
    (fun _ : Fin 1 => -((l * N : ℕ) : ℤ)) + (M - l) • (fun _ : Fin 1 => -(N : ℤ)) =
      M • (fun _ : Fin 1 => -(N : ℤ)) := by
  funext t
  show -((l * N : ℕ) : ℤ) + (M - l) • (-(N : ℤ)) = M • (-(N : ℤ))
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast [Nat.cast_sub hl]
  ring

private theorem coneDcPartsP3_sum_single {D : Type u} [CommRing D] {ι : Type*} (S : Finset ι)
    (l : Fin 1 → ℤ) (c : ι → D) :
    ∑ i ∈ S, (AddMonoidAlgebra.single l (c i) : Laurent D 1) =
      AddMonoidAlgebra.single l (∑ i ∈ S, c i) :=
  (map_sum (AddMonoidAlgebra.singleAddHom l) c S).symm

private theorem coneDcPartsP3_append_weights {s a : ℕ} (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private theorem coneDcPartsP3_equation_G {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (i : Fin m) :
    ∃ (M : ℕ) (c : ℕ → logGr x Y e N nY nE), 1 ≤ M ∧
      (∀ l, c l ∈ coneDcPartsP3Ideal x Y e N nY nE (l * N)) ∧
      logConeX x Y e N nY nE i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * logConeX x Y e N nY nE i ^ (M - l) =
        0 := by
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  have h := hS.mem i
  rw [coneDcPartsP3_append_weights] at h
  obtain ⟨M, c, hM, hc, heq⟩ := (valuativeLevel_iff_equation _ _ N _).1 h
  have hb := fun l => coneDcPartsP3_monomial_mem x Y e N nY nE (l * N) (c l) (hc l)
  choose b hb hbI using hb
  refine ⟨M, fun l => Ideal.Quotient.mk _ (b l), hM, hbI, ?_⟩
  have hzero : logVertexX x Y e N nY nE i ^ M +
      ∑ l ∈ Finset.Icc 1 M, b l * logVertexX x Y e N nY nE i ^ (M - l) = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_pow, ZeroMemClass.coe_zero,
      AddSubmonoidClass.coe_finsetSum]
    have hX : ((logVertexX x Y e N nY nE i : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
        AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i) := rfl
    have hterm : ∀ l ∈ Finset.Icc 1 M,
        ((b l * logVertexX x Y e N nY nE i ^ (M - l) : logVertexAlgebra x Y e N nY nE) :
          Laurent D 1) =
          AddMonoidAlgebra.single (M • (fun _ : Fin 1 => -(N : ℤ))) (c l * x i ^ (M - l)) := by
      intro l hl
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hb l, hX, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, coneDcPartsP3_exp M l N (Finset.mem_Icc.1 hl).2]
    rw [Finset.sum_congr rfl hterm, coneDcPartsP3_sum_single, hX, AddMonoidAlgebra.single_pow,
      ← AddMonoidAlgebra.single_add, heq, AddMonoidAlgebra.single_zero]
  have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) hzero
  rw [map_zero, map_add, map_sum] at h2
  simpa only [map_mul, map_pow, logConeX] using h2

private def coneDcPartsP3Retract {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) :
    logGrRed x Y e N nY nE →+* logGrRed x Y e N nY nE :=
  G''.val.toRingHom.comp ((RingEquiv.ofBijective _ hG₂).symm.toRingHom.comp (Ideal.Quotient.mk _))

private theorem coneDcPartsP3_retract_sub {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (z : logGrRed x Y e N nY nE) :
    z - coneDcPartsP3Retract G'' hG₂ z ∈ Ideal.span (Set.range (logGrRedE x Y e N nY nE)) := by
  rw [← Ideal.Quotient.eq]
  have h := (RingEquiv.ofBijective _ hG₂).apply_symm_apply (Ideal.Quotient.mk _ z)
  rw [RingEquiv.ofBijective_apply] at h
  exact h.symm

private theorem coneDcPartsP3_retract_E {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (j : Fin s) :
    coneDcPartsP3Retract G'' hG₂ (logGrRedE x Y e N nY nE j) = 0 := by
  have hmem : Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))
      (logGrRedE x Y e N nY nE j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j))
  rw [coneDcPartsP3Retract, RingHom.comp_apply, RingHom.comp_apply, hmem, map_zero, map_zero]

private theorem coneDcPartsP3_equation_R {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (i : Fin m) :
    ∃ (M : ℕ) (c : ℕ → logGrRed x Y e N nY nE), 1 ≤ M ∧
      (∀ l, c l ∈ valuativeMonomialIdeal (fun j => coneDcPartsP3Retract G'' hG₂
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))) nY (l * N)) ∧
      coneDcPartsP3Retract G'' hG₂ (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ^ M +
        ∑ l ∈ Finset.Icc 1 M, c l * coneDcPartsP3Retract G'' hG₂
          (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ^ (M - l) = 0 := by
  obtain ⟨M, c, hM, hc, heq⟩ := coneDcPartsP3_equation_G hS i
  set χ := (coneDcPartsP3Retract G'' hG₂).comp (logGrRedMk x Y e N nY nE) with hχ
  refine ⟨M, fun l => χ (c l), hM, fun l => ?_, ?_⟩
  · have h1 := Ideal.mem_map_of_mem χ (hc l)
    rw [coneDcPartsP3Ideal, Ideal.map_sup, Ideal.map_span, Ideal.map_span] at h1
    have h2 : Ideal.span (χ '' Set.range fun j => Ideal.Quotient.mk
        (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j)) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact coneDcPartsP3_retract_E G'' hG₂ j
    rw [h2, sup_bot_eq] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨β, hβ, by simp only [hχ, map_prod, map_pow, RingHom.comp_apply]⟩
  · have h := congrArg χ heq
    rw [RingHom.map_add, RingHom.map_finsetSum χ,
      RingHom.map_zero, RingHom.map_pow] at h
    have hs : ∑ l ∈ Finset.Icc 1 M, χ (c l * logConeX x Y e N nY nE i ^ (M - l)) =
        ∑ l ∈ Finset.Icc 1 M, χ (c l) * χ (logConeX x Y e N nY nE i) ^ (M - l) :=
      Finset.sum_congr rfl fun l _ => by rw [RingHom.map_mul, RingHom.map_pow]
    rw [hs] at h
    exact h

private theorem coneDcPartsP3_base {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ∃ _ : IsLocalRing (logConeBase x Y e N nY nE), IsNoetherianRing (logConeBase x Y e N nY nE) ∧
      IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) := by
  have := hS.germ.isNoetherianRing
  have := hS.germ.isAdicComplete
  have hP : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := (logConeBase_equiv hS).1
  have hne := hP.ne_top
  have : Nontrivial (logConeBase x Y e N nY nE) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hloc : IsLocalRing (logConeBase x Y e N nY nE) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact ⟨hloc, inferInstance, LargeCharacteristic.sepFinite_quotient_isAdicComplete _ hne⟩

private theorem coneDcPartsP3_X_mem {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (i : Fin m) :
    logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈ logGrRedGrading x Y e N nY nE N :=
  Submodule.subset_span ⟨x i, logVertexX x Y e N nY nE i, rfl, rfl⟩

private theorem coneDcPartsP3_Y_mem {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin a) :
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
      logGrRedGrading x Y e N nY nE (nY j) :=
  Submodule.subset_span ⟨Y j, logVertexY x Y e N nY nE j, rfl, rfl⟩

private theorem coneDcPartsP3_E_mem {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin s) :
    logGrRedE x Y e N nY nE j ∈ logGrRedGrading x Y e N nY nE (nE j) :=
  Submodule.subset_span ⟨e j, logVertexE x Y e N nY nE j, rfl, rfl⟩

private theorem coneDcPartsP3_irr {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {k : ℕ}
    (hk : k ≠ 0) {z : logGrRed x Y e N nY nE} (hz : z ∈ logGrRedGrading x Y e N nY nE k) :
    z ∈ (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal :=
  (coneCompletion_mem_irrelevant_iff (𝒜 := logGrRedGrading x Y e N nY nE) z).2 (DirectSum.decompose_of_mem_ne _ hz hk)

private def coneDcPartsP3KH {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    Ideal (logGrRed x Y e N nY nE) :=
  Ideal.span (Set.range (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ∪
    Set.range (fun j => logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))) ∪
    Set.range (logGrRedE x Y e N nY nE))

private theorem coneDcPartsP3_sub_mem_KH {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (h : logGrRed x Y e N nY nE) :
    ∃ c : logConeBase x Y e N nY nE,
      h - algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c ∈
        coneDcPartsP3KH x Y e N nY nE := by
  obtain ⟨P, rfl⟩ := (logGrRed_isConeCompletionData hS).2 h
  refine ⟨MvPolynomial.constantCoeff (MvPolynomial.constantCoeff P), ?_⟩
  rw [← Ideal.Quotient.eq]
  set π := Ideal.Quotient.mk (coneDcPartsP3KH x Y e N nY nE) with hπ
  have hgen : ∀ v, π (logGrRedConeMap x Y e N nY nE (MvPolynomial.X v)) = 0 := by
    intro v
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, logGrRedConeMap, MvPolynomial.aeval_X]
    rcases v with j | j
    · exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Ideal.subset_span (Or.inr ⟨j.1, rfl⟩)
  have h1 : π.comp (logGrRedConeMap x Y e N nY nE).toRingHom =
      (π.comp (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))).comp
        MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hgen v
  have h2 : π.comp (MvPolynomial.eval₂Hom (logGrRedConeMap x Y e N nY nE).toRingHom
      fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) =
      ((π.comp (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))).comp
        MvPolynomial.constantCoeff).comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.constantCoeff_C]
      exact RingHom.congr_fun h1 r
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X,
        map_zero]
      rw [hπ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
  exact RingHom.congr_fun h2 P

private theorem coneDcPartsP3_KH_le {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hN : 0 < N)
    (hY : ∀ j, 0 < nY j) (hpos : ∀ j, 0 < nE j) :
    coneDcPartsP3KH x Y e N nY nE ≤
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal := by
  rw [coneDcPartsP3KH, Ideal.span_le]
  rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact coneDcPartsP3_irr hN.ne' (coneDcPartsP3_X_mem x Y e N nY nE i)
  · exact coneDcPartsP3_irr (hY j).ne' (coneDcPartsP3_Y_mem x Y e N nY nE j)
  · exact coneDcPartsP3_irr (hpos j).ne' (coneDcPartsP3_E_mem x Y e N nY nE j)

private theorem coneDcPartsP3_E_le {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hpos : ∀ j, 0 < nE j) :
    Ideal.span (Set.range (logGrRedE x Y e N nY nE)) ≤
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact coneDcPartsP3_irr (hpos j).ne' (coneDcPartsP3_E_mem x Y e N nY nE j)

private theorem coneDcPartsP3_irr_le_KH {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hpos : ∀ j, 0 < nE j) :
    (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal ≤
      coneDcPartsP3KH x Y e N nY nE := by
  intro h hh
  obtain ⟨c, hc⟩ := coneDcPartsP3_sub_mem_KH hS h
  have hle := coneDcPartsP3_KH_le (x := x) (Y := Y) (e := e) (N := N) (nY := nY) (nE := nE)
    hS.N_pos hS.nY_pos hpos
  have hcirr : algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c ∈
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal := by
    have := Ideal.sub_mem _ hh (hle hc)
    rwa [sub_sub_cancel] at this
  have hc0 : algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c = 0 := by
    rw [coneCompletion_mem_irrelevant_iff, DirectSum.decompose_of_mem_same _
      (SetLike.algebraMap_mem_graded (logGrRedGrading x Y e N nY nE) c)] at hcirr
    exact hcirr
  rw [hc0, sub_zero] at hc
  exact hc

private def coneDcPartsP3Xt {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (i : Fin m) : coneCompletion (logGrRedGrading x Y e N nY nE) :=
  algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
    (coneDcPartsP3Retract G'' hG₂ (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)))

private def coneDcPartsP3Yt {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (j : Fin a) : coneCompletion (logGrRedGrading x Y e N nY nE) :=
  algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
    (coneDcPartsP3Retract G'' hG₂
      (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))

private def coneDcPartsP3Ut {D : Type u} [CommRing D] {s m a f : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (u : Fin f → D)
    (k : Fin f) : coneCompletion (logGrRedGrading x Y e N nY nE) :=
  algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
    (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) (Ideal.Quotient.mk _ (u k)))

private def coneDcPartsP3Et {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin s) :
    coneCompletion (logGrRedGrading x Y e N nY nE) :=
  algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
    (logGrRedE x Y e N nY nE j)

private def coneDcPartsP3T {D : Type u} [CommRing D] {s m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (u : Fin f → D) :
    Fin (a + (f + s)) → coneCompletion (logGrRedGrading x Y e N nY nE) :=
  Fin.append (coneDcPartsP3Yt G'' hG₂) (Fin.append (coneDcPartsP3Ut x Y e N nY nE u)
    (coneDcPartsP3Et x Y e N nY nE))

private theorem coneDcPartsP3_mem_max {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    {h : logGrRed x Y e N nY nE} {c : logConeBase x Y e N nY nE} (hc : ¬ IsUnit c)
    (hh : h - algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c ∈
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal) :
    algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE)) h ∈
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
  obtain ⟨_, _, _⟩ := coneDcPartsP3_base hS
  have h𝒜 := (logGrRed_isConeCompletionData hS).1
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  have h0 : coneComponent (logGrRedGrading x Y e N nY nE) 0
      (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE)) h) =
      algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c := by
    rw [coneComponent_algebraMap]
    have h1 := (coneCompletion_mem_irrelevant_iff _).1 hh
    rw [coneCompletion_decompose_sub, DirectSum.decompose_of_mem_same _
      (SetLike.algebraMap_mem_graded (logGrRedGrading x Y e N nY nE) c), sub_eq_zero] at h1
    exact h1
  rw [mem_maximalIdeal, mem_nonunits_iff, coneCompletion_isUnit_iff h𝒜.zero_eq h𝒜.injective h0]
  exact hc

private theorem coneDcPartsP3_ker_mem {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {z : D} (hz : z ∈ Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) :
    Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) z = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  show z ∈ logConeKer x Y e N nY nE
  rw [logConeKer_eq hS]
  exact Ideal.subset_span hz

private theorem coneDcPartsP3_not_isUnit_mk {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {d : D} (hd : d ∈ maximalIdeal D) :
    ¬ IsUnit (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d) := by
  rintro ⟨v, hv⟩
  obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : logConeBase x Y e N nY nE)
  have hP : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := (logConeBase_equiv hS).1
  have hone : Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) (d * d') = 1 := by
    rw [map_mul, hd', ← hv, Units.mul_inv]
  have hmem : d * d' - 1 ∈ maximalIdeal D :=
    IsLocalRing.le_maximalIdeal hP.ne_top (Ideal.Quotient.eq.1 (by rw [hone, map_one]))
  have h1 : (1 : D) ∈ maximalIdeal D := by
    have := Ideal.sub_mem _ (Ideal.mul_mem_right d' _ hd) hmem
    rwa [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 h1)

private theorem coneDcPartsP3_T_E {D : Type u} [CommRing D] {s m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (u : Fin f → D) (j : Fin s) :
    coneDcPartsP3T G'' hG₂ u (Fin.natAdd a (Fin.natAdd f j)) = coneDcPartsP3Et x Y e N nY nE j := by
  simp only [coneDcPartsP3T, Fin.append_right]

private theorem coneDcPartsP3_T_U {D : Type u} [CommRing D] {s m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (u : Fin f → D) (k : Fin f) :
    coneDcPartsP3T G'' hG₂ u (Fin.natAdd a (Fin.castAdd s k)) = coneDcPartsP3Ut x Y e N nY nE u k := by
  simp only [coneDcPartsP3T, Fin.append_right, Fin.append_left]

private theorem coneDcPartsP3_T_Y {D : Type u} [CommRing D] {s m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (u : Fin f → D) (j : Fin a) :
    coneDcPartsP3T G'' hG₂ u (Fin.castAdd (f + s) j) = coneDcPartsP3Yt G'' hG₂ j := by
  simp only [coneDcPartsP3T, Fin.append_left]

private theorem coneDcPartsP3_E_mem_Kt {D : Type u} [CommRing D] {s m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (u : Fin f → D) {z : logGrRed x Y e N nY nE}
    (hz : z ∈ Ideal.span (Set.range (logGrRedE x Y e N nY nE))) :
    algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE)) z ∈
      Ideal.span (Set.range (coneDcPartsP3Xt G'' hG₂) ∪ Set.range (coneDcPartsP3T G'' hG₂ u)) := by
  have h1 := Ideal.mem_map_of_mem
    (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))) hz
  rw [Ideal.map_span] at h1
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact Ideal.subset_span (Or.inr ⟨_, coneDcPartsP3_T_E G'' hG₂ u j⟩)

private theorem coneDcPartsP3_KH_mem_Kt {D : Type u} [CommRing D] {s m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (u : Fin f → D) {z : logGrRed x Y e N nY nE}
    (hz : z ∈ coneDcPartsP3KH x Y e N nY nE) :
    algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE)) z ∈
      Ideal.span (Set.range (coneDcPartsP3Xt G'' hG₂) ∪ Set.range (coneDcPartsP3T G'' hG₂ u)) := by
  have h1 := Ideal.mem_map_of_mem
    (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))) hz
  rw [coneDcPartsP3KH, Ideal.map_span] at h1
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨_, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
  · have h2 := coneDcPartsP3_E_mem_Kt G'' hG₂ u (coneDcPartsP3_retract_sub G'' hG₂
      (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)))
    rw [map_sub] at h2
    have h3 := Ideal.add_mem _ h2 (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    rwa [coneDcPartsP3Xt, sub_add_cancel] at h3
  · have h2 := coneDcPartsP3_E_mem_Kt G'' hG₂ u (coneDcPartsP3_retract_sub G'' hG₂
      (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
    rw [map_sub] at h2
    have h3 := Ideal.add_mem _ h2 (Ideal.subset_span (Or.inr ⟨_, coneDcPartsP3_T_Y G'' hG₂ u j⟩))
    rwa [coneDcPartsP3Yt, sub_add_cancel] at h3
  · exact Ideal.subset_span (Or.inr ⟨_, coneDcPartsP3_T_E G'' hG₂ u j⟩)

private theorem coneDcPartsP3_U_mem_Kt {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hpos : ∀ j, 0 < nE j) (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) {c : logConeBase x Y e N nY nE} (hc : ¬ IsUnit c) :
    algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c) ∈
      Ideal.span (Set.range (coneDcPartsP3Xt G'' hG₂) ∪ Set.range (coneDcPartsP3T G'' hG₂ u)) := by
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hd : d ∈ maximalIdeal D := (mem_maximalIdeal _).2 fun hu => hc (hu.map _)
  rw [← hS.preLift.1] at hd
  have h1 := Ideal.mem_map_of_mem ((algebraMap (logGrRed x Y e N nY nE)
    (coneCompletion (logGrRedGrading x Y e N nY nE))).comp ((algebraMap (logConeBase x Y e N nY nE)
      (logGrRed x Y e N nY nE)).comp (Ideal.Quotient.mk _))) hd
  rw [Ideal.map_span] at h1
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply,
      coneDcPartsP3_ker_mem hS (Or.inl (Or.inl ⟨i, rfl⟩)), map_zero, map_zero]
    exact zero_mem _
  · rw [RingHom.comp_apply, RingHom.comp_apply,
      coneDcPartsP3_ker_mem hS (Or.inl (Or.inr ⟨j, rfl⟩)), map_zero, map_zero]
    exact zero_mem _
  · have hk : ((algebraMap (logGrRed x Y e N nY nE)
        (coneCompletion (logGrRedGrading x Y e N nY nE))).comp ((algebraMap (logConeBase x Y e N nY nE)
          (logGrRed x Y e N nY nE)).comp (Ideal.Quotient.mk _))) (u k) =
        coneDcPartsP3Ut x Y e N nY nE u k := rfl
    rw [hk]
    exact Ideal.subset_span (Or.inr ⟨_, coneDcPartsP3_T_U G'' hG₂ u k⟩)
  · rw [RingHom.comp_apply, RingHom.comp_apply,
      coneDcPartsP3_ker_mem hS (Or.inr ⟨j, hpos j, rfl⟩), map_zero, map_zero]
    exact zero_mem _

private theorem coneDcPartsP3_span {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) :
    Ideal.span (Set.range (coneDcPartsP3Xt G'' hG₂) ∪ Set.range (coneDcPartsP3T G'' hG₂ u)) =
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
  obtain ⟨_, _, _⟩ := coneDcPartsP3_base hS
  have h𝒜 := (logGrRed_isConeCompletionData hS).1
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  have hirr : ∀ z ∈ (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal,
      algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE)) z ∈
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    intro z hz
    refine coneDcPartsP3_mem_max hS (c := 0) not_isUnit_zero ?_
    rwa [map_zero, sub_zero]
  have hEirr := coneDcPartsP3_E_le (x := x) (Y := Y) (e := e) (N := N) (nY := nY) hpos
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩)
    · refine hirr _ ?_
      have h1 := Ideal.sub_mem _
        (coneDcPartsP3_irr hS.N_pos.ne' (coneDcPartsP3_X_mem x Y e N nY nE i))
        (hEirr (coneDcPartsP3_retract_sub G'' hG₂
          (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))))
      rwa [sub_sub_cancel] at h1
    · refine Fin.addCases (fun j => ?_) (fun k => ?_) k
      · rw [SetLike.mem_coe, coneDcPartsP3_T_Y]
        refine hirr _ ?_
        have h1 := Ideal.sub_mem _
          (coneDcPartsP3_irr (hS.nY_pos j).ne' (coneDcPartsP3_Y_mem x Y e N nY nE j))
          (hEirr (coneDcPartsP3_retract_sub G'' hG₂
            (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))))
        rwa [sub_sub_cancel] at h1
      · refine Fin.addCases (fun k => ?_) (fun j => ?_) k
        · rw [SetLike.mem_coe, coneDcPartsP3_T_U]
          have huk : u k ∈ maximalIdeal D := by
            rw [← hS.preLift.1]
            exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
          refine coneDcPartsP3_mem_max hS (coneDcPartsP3_not_isUnit_mk hS huk) ?_
          rw [sub_self]
          exact zero_mem _
        · rw [SetLike.mem_coe, coneDcPartsP3_T_E]
          exact hirr _ (coneDcPartsP3_irr (hpos j).ne' (coneDcPartsP3_E_mem x Y e N nY nE j))
  · intro z hz
    obtain ⟨c, hc⟩ := h𝒜.zero_eq _ (coneComponent_mem 0 z)
    have hsub : coneComponent (logGrRedGrading x Y e N nY nE) 0
        (z - algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
          (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c)) = 0 := by
      rw [coneComponent_sub, coneComponent_algebraMap, DirectSum.decompose_of_mem_same _
        (SetLike.algebraMap_mem_graded (logGrRedGrading x Y e N nY nE) c), hc, sub_self]
    have h1 := Ideal.map_mono (coneDcPartsP3_irr_le_KH hS hpos)
      (coneCompletion_mem_map_of_zero hsub)
    have hle : Ideal.map (algebraMap (logGrRed x Y e N nY nE)
        (coneCompletion (logGrRedGrading x Y e N nY nE))) (coneDcPartsP3KH x Y e N nY nE) ≤
        Ideal.span (Set.range (coneDcPartsP3Xt G'' hG₂) ∪ Set.range (coneDcPartsP3T G'' hG₂ u)) :=
      Ideal.map_le_iff_le_comap.2 fun y hy => Ideal.mem_comap.2 (coneDcPartsP3_KH_mem_Kt G'' hG₂ u hy)
    have h2 := hle h1
    have hcu : ¬ IsUnit c := fun hu =>
      (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hz)) (coneCompletion_isUnit_of hu hc.symm)
    have h3 := Ideal.add_mem _ h2 (coneDcPartsP3_U_mem_Kt hS hpos G'' hG₂ hcu)
    rwa [sub_add_cancel] at h3

private theorem coneDcPartsP3_equation_Dc {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (i : Fin m) :
    ∃ (M : ℕ) (c : ℕ → coneCompletion (logGrRedGrading x Y e N nY nE)), 1 ≤ M ∧
      (∀ l, c l ∈ valuativeMonomialIdeal (coneDcPartsP3Yt G'' hG₂) nY (l * N)) ∧
      coneDcPartsP3Xt G'' hG₂ i ^ M +
        ∑ l ∈ Finset.Icc 1 M, c l * coneDcPartsP3Xt G'' hG₂ i ^ (M - l) = 0 := by
  obtain ⟨M, c, hM, hc, heq⟩ := coneDcPartsP3_equation_R hS G'' hG₂ i
  refine ⟨M, fun l => algebraMap (logGrRed x Y e N nY nE)
    (coneCompletion (logGrRedGrading x Y e N nY nE)) (c l), hM, fun l => ?_, ?_⟩
  · exact coneDcPartsP3_map_monomialIdeal _ _ nY (l * N) (Ideal.mem_map_of_mem _ (hc l))
  · have h := congrArg (algebraMap (logGrRed x Y e N nY nE)
      (coneCompletion (logGrRedGrading x Y e N nY nE))) heq
    rw [RingHom.map_add, map_sum (M := logGrRed x Y e N nY nE), RingHom.map_zero,
      RingHom.map_pow] at h
    have hs : ∀ l ∈ Finset.Icc 1 M, algebraMap (logGrRed x Y e N nY nE)
        (coneCompletion (logGrRedGrading x Y e N nY nE)) (c l * coneDcPartsP3Retract G'' hG₂
          (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ^ (M - l)) =
        algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE)) (c l) *
          coneDcPartsP3Xt G'' hG₂ i ^ (M - l) := fun l _ => by
      rw [RingHom.map_mul, RingHom.map_pow]; rfl
    rw [Finset.sum_congr rfl hs] at h
    exact h

private theorem coneDcPartsP3_pow_mem_of_eq {R : Type*} [CommRing R] {K M : Ideal R}
    (hKM : K ≤ M) {z : R} (hz : z ∈ M) {n : ℕ} {c : ℕ → R}
    (hc : ∀ l, 1 ≤ l → l ≤ n → c l ∈ K ^ l)
    (heq : z ^ n + ∑ l ∈ Finset.Icc 1 n, c l * z ^ (n - l) = 0) : z ^ n ∈ K * M ^ (n - 1) := by
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.1 hl
  obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
  have h1 : c (t + 1) ∈ K * M ^ t := by
    have h := hc (t + 1) hl1 hln
    rw [pow_succ'] at h
    exact Ideal.mul_mono_right (Ideal.pow_right_mono hKM t) h
  have h2 := Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow hz (n - (t + 1)))
  rw [mul_assoc, ← pow_add] at h2
  rwa [show t + (n - (t + 1)) = n - 1 by omega] at h2

private theorem coneDcPartsP3_nY_le {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ : ℕ} {Ng : ℕ} {g : Gauge Ng} {m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (j : Fin a) : nY j ≤ N := by
  have hNposQ : (0 : ℚ) < N := by exact_mod_cast hS.N_pos
  have h := (hS.lift.2.2.1 j).2
  rw [hS.w_eq j, div_le_one hNposQ] at h
  exact_mod_cast h

private theorem coneDcPartsP3_psi_X {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    {ψ : MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
      coneCompletion (logGrRedGrading x Y e N nY nE)}
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))).comp
        (logGrRedConeMap x Y e N nY nE).toRingHom) (v : LogConeVar a nE) :
    ψ (MvPowerSeries.X v) = algebraMap (logGrRed x Y e N nY nE)
      (coneCompletion (logGrRedGrading x Y e N nY nE))
      (logGrRedMk x Y e N nY nE (logConeGen x Y e N nY nE v)) := by
  have h := RingHom.congr_fun hψ (MvPolynomial.X v)
  rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, logGrRedConeMap,
    MvPolynomial.aeval_X] at h
  exact h

private theorem coneDcPartsP3_psi_C {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    {ψ : MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
      coneCompletion (logGrRedGrading x Y e N nY nE)}
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))).comp
        (logGrRedConeMap x Y e N nY nE).toRingHom) (c : logConeBase x Y e N nY nE) :
    ψ (MvPowerSeries.C c) = algebraMap (logGrRed x Y e N nY nE)
      (coneCompletion (logGrRedGrading x Y e N nY nE))
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c) := by
  have h := RingHom.congr_fun hψ (MvPolynomial.C c)
  rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes] at h
  exact h

private theorem coneDcPartsP3_reduction_step {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ : ℕ} {Ng : ℕ} {g : Gauge Ng} {m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) {K : Ideal (coneCompletion (logGrRedGrading x Y e N nY nE))}
    (hTK : ∀ k, coneDcPartsP3T G'' hG₂ u k ∈ K)
    (hM : maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) =
      K ⊔ Ideal.span (Set.range (coneDcPartsP3Xt G'' hG₂))) (i : Fin m) :
    ∃ k, coneDcPartsP3Xt G'' hG₂ i ^ (k + 1) ∈
      K * maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) ^ k := by
  obtain ⟨M, c, hM1, hc, heq⟩ := coneDcPartsP3_equation_Dc hS.toIsLogConeData G'' hG₂ i
  have hYK : Ideal.span (Set.range (coneDcPartsP3Yt G'' hG₂)) ≤ K := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hTK (Fin.castAdd (f + s) j)
    rwa [coneDcPartsP3_T_Y] at this
  have hxmax : coneDcPartsP3Xt G'' hG₂ i ∈
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    rw [hM]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨M - 1, ?_⟩
  rw [Nat.sub_add_cancel hM1]
  refine coneDcPartsP3_pow_mem_of_eq (le_trans le_sup_left hM.ge) hxmax (fun l _ _ => ?_) heq
  exact Ideal.pow_right_mono hYK l (coneDcPartsP3_monomialIdeal_le_pow _ nY hS.N_pos
    (coneDcPartsP3_nY_le hS) l (hc l))

private theorem coneDcPartsP3_dim {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] :
    ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE)) =
      ((a + (f + s) : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨_, _, _⟩ := coneDcPartsP3_base hS
  have h𝒜 := (logGrRed_isConeCompletionData hS).1
  obtain ⟨_, -, -, ψ, -, hfin, htf⟩ := coneCompletion_structure _ h𝒜
  let := ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (coneCompletion (logGrRedGrading x Y e N nY nE)) := hfin
  have hinj : Function.Injective (algebraMap (MvPowerSeries (LogConeVar a nE)
      (logConeBase x Y e N nY nE)) (coneCompletion (logGrRedGrading x Y e N nY nE))) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra h0
    exact one_ne_zero (htf r 1 h0 (by rw [mul_one]; exact hr))
  rw [← ringKrullDim_eq_of_isIntegral hinj]
  obtain ⟨-, κ, _, ⟨θ⟩⟩ := logConeBase_equiv hS
  rw [ringKrullDim_eq_of_ringEquiv ((coneDcPartsP3MapEquiv θ).trans
    (coneStratumCurryEquiv _ _ κ)), ringKrullDim_mvPowerSeries]
  have h1 : (Finset.univ.filter fun j => nE j = 0) = ∅ :=
    Finset.filter_false_of_mem fun j _ => (hpos j).ne'
  have h2 : Fintype.card {j : Fin s // 0 < nE j} = s := by
    rw [Fintype.card_subtype, Finset.filter_true_of_mem fun j _ => hpos j, Finset.card_univ,
      Fintype.card_fin]
  have hc : Fintype.card (LogConeVar a nE ⊕ Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) =
      a + (f + s) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, h1, h2,
      Finset.card_empty]
    omega
  rw [hc]

private theorem coneDcPartsP3_charP {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] :
    CharP (coneCompletion (logGrRedGrading x Y e N nY nE)) (ringChar (ResidueField D)) ∧
      CharP (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
        (ringChar (ResidueField D)) := by
  have hp := hS.germ.prime_residueChar
  have hker : Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
      ((ringChar (ResidueField D) : ℕ) : D) = 0 := by
    rcases hS.germ.vertical with h0 | ⟨hs, hv⟩
    · rw [h0, map_zero]
    · rw [Ideal.Quotient.eq_zero_iff_mem]
      have hmem : e ⟨0, hs⟩ ∈ RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
        show e ⟨0, hs⟩ ∈ logConeKer x Y e N nY nE
        rw [logConeKer_eq hS]
        exact Ideal.subset_span (Or.inr ⟨⟨0, hs⟩, hpos _, rfl⟩)
      exact (Ideal.span_singleton_le_iff_mem _).2 hmem (hv ⟨0, hs⟩)
  have h0 : ((ringChar (ResidueField D) : ℕ) : coneCompletion (logGrRedGrading x Y e N nY nE)) = 0 := by
    rw [← map_natCast ((algebraMap (logGrRed x Y e N nY nE)
      (coneCompletion (logGrRedGrading x Y e N nY nE))).comp ((algebraMap (logConeBase x Y e N nY nE)
        (logGrRed x Y e N nY nE)).comp (Ideal.Quotient.mk _))), RingHom.comp_apply,
      RingHom.comp_apply, hker, map_zero, map_zero]
  have h1 : ((ringChar (ResidueField D) : ℕ) :
      ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) = 0 := by
    rw [← map_natCast (residue (coneCompletion (logGrRedGrading x Y e N nY nE))), h0, map_zero]
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 h0, (CharP.charP_iff_prime_eq_zero hp).2 h1⟩

private theorem coneDcPartsP3_monomial_le_centre {D : Type u} [CommRing D] {s m a f : ℕ}
    {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hN : 0 < N) {w : Fin a → ℚ} (hw : ∀ j, w j = (nY j : ℚ) / N)
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom)) (u : Fin f → D)
    {Φ : MvPowerSeries (Fin (a + (f + s))) (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) →+*
      coneCompletion (logGrRedGrading x Y e N nY nE)}
    (hΦX : ∀ k, Φ (MvPowerSeries.X k) = coneDcPartsP3T G'' hG₂ u k)
    (W : Fin (a + (f + s)) → ℝ) (hWdef : W = Fin.append (fun j => (w j : ℝ)) (fun _ => 0))
    (hW : ∀ k, 0 ≤ W k) (l : ℕ) :
    valuativeMonomialIdeal (coneDcPartsP3Yt G'' hG₂) nY (l * N) ≤
      ((Centre.standard (k := ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) W hW).ideal
        (l : ℝ)).map Φ := by
  set C := Centre.standard (k := ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) W hW
    with hC
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  let b : Fin (a + (f + s)) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.append β (fun _ => 0))
  have hb : ∀ k, b k = Fin.append β (fun _ : Fin (f + s) => 0) k := fun k => rfl
  have hmem : familyMonomial C.Y b ∈ C.ideal l := by
    refine C.familyMonomial_mem_ideal ?_
    show (l : ℝ) ≤ exponentWeight W b
    rw [exponentWeight, Fin.sum_univ_add]
    simp only [hb, hWdef, Fin.append_left, Fin.append_right, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hβ' : ((l * N : ℕ) : ℝ) ≤ ∑ j, ((nY j * β j : ℕ) : ℝ) := by exact_mod_cast hβ
    have hwj : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
      rw [hw j]
      push_cast
      rfl
    simp only [hwj]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [show ∑ j, (β j : ℝ) * ((nY j : ℝ) / N) = (∑ j, ((nY j * β j : ℕ) : ℝ)) / N by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring]
    rw [le_div_iff₀ hNpos]
    push_cast at hβ' ⊢
    linarith
  have hmap : Φ (familyMonomial C.Y b) = ∏ j, coneDcPartsP3Yt G'' hG₂ j ^ β j := by
    simp only [familyMonomial, hC, Centre.standard, map_prod, map_pow, hΦX]
    rw [Fin.prod_univ_add]
    simp [hb, coneDcPartsP3T]
  rw [SetLike.mem_coe, ← hmap]
  exact Ideal.mem_map_of_mem Φ hmem

theorem logConeDc_inv_le (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)]
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₁ : Function.Bijective (MvPolynomial.eval₂Hom G''.val.toRingHom (logGrRedE x Y e N nY nE)))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom))
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] :
    ClassDD.inv (coneCompletion (logGrRedGrading x Y e N nY nE)) g ≤ logInv1 D e g := by
  classical
  have hSd := hS.toIsLogConeData
  obtain ⟨_, _, _⟩ := coneDcPartsP3_base hSd
  have h𝒜 := (logGrRed_isConeCompletionData hSd).1
  obtain ⟨_, hNo, hCo, -⟩ := coneCompletion_structure _ h𝒜
  obtain ⟨hch, hchR⟩ := coneDcPartsP3_charP hSd hpos
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hSd.germ.prime_residueChar⟩
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := ringChar (ResidueField D))
    (D := coneCompletion (logGrRedGrading x Y e N nY nE))
  have hmax := coneDcPartsP3_span hSd hpos G'' hG₂ (u := u)
  have hnil : ∀ i, ∃ r : ℕ, coneDcPartsP3Xt G'' hG₂ i ^ r ∈
      Ideal.span (Set.range (coneDcPartsP3T G'' hG₂ u)) := by
    intro i
    obtain ⟨M, c, hM1, hc, heq⟩ := coneDcPartsP3_equation_Dc hSd G'' hG₂ i
    refine ⟨M, ?_⟩
    rw [eq_neg_of_add_eq_zero_left heq]
    refine neg_mem (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
    have hl1 : 1 ≤ l * N := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by have := (Finset.mem_Icc.1 hl).1; omega) hSd.N_pos.ne')
    have h1 := coneDcPartsP3_monomialIdeal_le_span (coneDcPartsP3Yt G'' hG₂) nY hl1 (hc l)
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨Fin.castAdd (f + s) j, coneDcPartsP3_T_Y G'' hG₂ u j⟩
  obtain ⟨Φ, -, hΦX, hΦ, hsurj⟩ := Descent.liftProjection_exists_projection ι hι
    (coneDcPartsP3_dim hSd hpos) (coneDcPartsP3T G'' hG₂ u) (coneDcPartsP3Xt G'' hG₂) hmax hnil
  obtain ⟨F, hF⟩ := LocalInvariant.exists_isCharacteristicSystem hΦ (coneDcPartsP3Xt G'' hG₂)
  set W : Fin (a + (f + s)) → ℝ := Fin.append (fun j => (w j : ℝ)) (fun _ => 0) with hWdef
  have hw := hS.lift.2.2.1
  have hW : ∀ k, 0 ≤ W k := fun k => by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) k
    · rw [hWdef, Fin.append_left]
      exact_mod_cast (hw j).1.le
    · rw [hWdef, Fin.append_right]
  have hW1 : ∀ k, (Centre.standard (k := ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
      W hW).w k ≤ 1 := fun k => by
    show W k ≤ 1
    refine Fin.addCases (fun j => ?_) (fun k => ?_) k
    · rw [hWdef, Fin.append_left]
      exact_mod_cast (hw j).2
    · rw [hWdef, Fin.append_right]
      exact zero_le_one
  have hxeq := fun i => coneDcPartsP3_equation_Dc hSd G'' hG₂ i
  choose M c hM1 hc heq using hxeq
  have hadm := Descent.liftProjection_admissible_of_monic hΦ (coneDcPartsP3Xt G'' hG₂) hF
    (Centre.standard W hW) hW1 (∑ i, M i) fun i => ⟨fun l => if l ≤ M i then c i l else 0,
      fun l _ _ => by
        show (if l ≤ M i then c i l else 0) ∈ _
        split_ifs
        · exact coneDcPartsP3_monomial_le_centre hSd.N_pos hS.w_eq G'' hG₂ u hΦX W hWdef hW l (hc i l)
        · exact zero_mem _,
      coneDcPartsP3_pad (Finset.single_le_sum (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i))
        (heq i)⟩
  have hle : ClassDD.inv (coneCompletion (logGrRedGrading x Y e N nY nE)) g ≤
      ENNReal.ofReal (g.psi W) :=
    iInf_le (fun P : WeightedProjection (coneCompletion (logGrRedGrading x Y e N nY nE)) =>
        ENNReal.ofReal (g.psi P.w))
      { n := a + (f + s), φ := Φ, isProjection := hΦ, w := W, w_nonneg := hW, m := m,
        x := coneDcPartsP3Xt G'' hG₂, surjective_eval := hsurj, system := F,
        isCharacteristicSystem := hF, admissible := hadm }
  have hdim : a + (f + s) ≤ Ng := by
    obtain ⟨n, hn, hdn, -⟩ := hSd.germ.equidimensional
    rw [hS.lift.2.1] at hdn
    have : a + f + s = n := by exact_mod_cast hdn
    omega
  rw [← hS.lift.2.2.2.1]
  refine hle.trans (le_of_eq ?_)
  rw [hWdef, logStratumInv_psi_append g _ (fun j => by exact_mod_cast (hw j).1.le) hdim]

theorem logConeDc_reduction (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)]
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₁ : Function.Bijective (MvPolynomial.eval₂Hom G''.val.toRingHom (logGrRedE x Y e N nY nE)))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom))
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    (ψ : MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
      coneCompletion (logGrRedGrading x Y e N nY nE))
    (hψ : ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))).comp
        (logGrRedConeMap x Y e N nY nE).toRingHom) :
    ∃ k : ℕ, maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) ^ (k + 1) =
      (Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) ⊔
        (maximalIdeal D).map ((ψ.comp MvPowerSeries.C).comp (Ideal.Quotient.mk _))) *
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) ^ k := by
  have hSd := hS.toIsLogConeData
  obtain ⟨_, _, _⟩ := coneDcPartsP3_base hSd
  have hmax := coneDcPartsP3_span hSd hpos G'' hG₂ (u := u)
  have hE : ∀ z ∈ Ideal.span (Set.range (logGrRedE x Y e N nY nE)),
      algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE)) z ∈
        Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) := by
    intro z hz
    have h1 := Ideal.mem_map_of_mem
      (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))) hz
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨Sum.inr ⟨j, hpos j⟩, coneDcPartsP3_psi_X hψ _⟩
  have hTK : ∀ k, coneDcPartsP3T G'' hG₂ u k ∈
      Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) ⊔
        (maximalIdeal D).map ((ψ.comp MvPowerSeries.C).comp (Ideal.Quotient.mk _)) := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun k => ?_) k
    · rw [coneDcPartsP3_T_Y]
      refine Ideal.mem_sup_left ?_
      have h1 := hE _ (coneDcPartsP3_retract_sub G'' hG₂
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
      rw [map_sub] at h1
      have h0 : algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
          (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))) ∈
          Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) :=
        Ideal.subset_span ⟨Sum.inl j, coneDcPartsP3_psi_X hψ _⟩
      have h2 := Ideal.sub_mem _ h0 h1
      rwa [sub_sub_cancel] at h2
    · refine Fin.addCases (fun k => ?_) (fun j => ?_) k
      · rw [coneDcPartsP3_T_U]
        refine Ideal.mem_sup_right ?_
        have huk : u k ∈ maximalIdeal D := by
          rw [← hS.preLift.1]
          exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
        have h1 := Ideal.mem_map_of_mem ((ψ.comp MvPowerSeries.C).comp (Ideal.Quotient.mk _)) huk
        rwa [RingHom.comp_apply, RingHom.comp_apply, coneDcPartsP3_psi_C hψ] at h1
      · rw [coneDcPartsP3_T_E]
        exact Ideal.mem_sup_left (Ideal.subset_span ⟨Sum.inr ⟨j, hpos j⟩, coneDcPartsP3_psi_X hψ _⟩)
  have hKmax : Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) ⊔
      (maximalIdeal D).map ((ψ.comp MvPowerSeries.C).comp (Ideal.Quotient.mk _)) ≤
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      show ψ (MvPowerSeries.X v) ∈ _
      rw [coneDcPartsP3_psi_X hψ]
      refine coneDcPartsP3_mem_max hSd (c := 0) not_isUnit_zero ?_
      rw [map_zero, sub_zero]
      rcases v with j | j
      · exact coneDcPartsP3_irr (hSd.nY_pos j).ne' (coneDcPartsP3_Y_mem x Y e N nY nE j)
      · exact coneDcPartsP3_irr (hpos j.1).ne' (coneDcPartsP3_E_mem x Y e N nY nE j.1)
    · refine Ideal.map_le_iff_le_comap.2 fun d hd => Ideal.mem_comap.2 ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, coneDcPartsP3_psi_C hψ]
      refine coneDcPartsP3_mem_max hSd (coneDcPartsP3_not_isUnit_mk hSd hd) ?_
      rw [sub_self]
      exact zero_mem _
  have hM : maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) =
      (Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) ⊔
        (maximalIdeal D).map ((ψ.comp MvPowerSeries.C).comp (Ideal.Quotient.mk _))) ⊔
        Ideal.span (Set.range (coneDcPartsP3Xt G'' hG₂)) := by
    apply le_antisymm
    · refine le_trans hmax.ge ?_
      rw [Ideal.span_union]
      refine sup_le le_sup_right ?_
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact Ideal.mem_sup_left (hTK k)
    · refine sup_le hKmax (le_trans ?_ hmax.le)
      exact Ideal.span_mono Set.subset_union_left
  have hz : ∀ i, ∃ k, coneDcPartsP3Xt G'' hG₂ i ^ (k + 1) ∈
      (Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) ⊔
        (maximalIdeal D).map ((ψ.comp MvPowerSeries.C).comp (Ideal.Quotient.mk _))) *
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) ^ k := by
    intro i
    exact coneDcPartsP3_reduction_step hS G'' hG₂ hTK hM i
  exact coneDcPartsP3_reduction_of (coneDcPartsP3Xt G'' hG₂) hM hz

end Split

end LargeCharacteristic.Mixed

end
