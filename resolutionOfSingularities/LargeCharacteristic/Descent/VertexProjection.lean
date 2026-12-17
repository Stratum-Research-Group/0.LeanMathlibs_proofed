import LargeCharacteristic.Descent.VertexParts
import LargeCharacteristic.Descent.VertexReesR
import LargeCharacteristic.Descent.VertexScaled
import LargeCharacteristic.Descent.VertexTensorProjection
import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.LocalInvariant.AdmissibleFacts
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.Invariant.AnyField

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

section GlueHelpers

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

private theorem glue_algebraMap_tmul {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (r : R) :
    (algebraMap R A r ⊗ₜ[R] (1 : B)) = (1 : A) ⊗ₜ[R] algebraMap R B r := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]

private theorem glue_completion_mem {A : Type*} [CommRing A] [IsNoetherianRing A]
    (o : Ideal A) [o.IsPrime] (z : A) (hz : z ∈ o) :
    algebraMap (Localization.AtPrime o) (Completion (Localization.AtPrime o))
      (algebraMap A (Localization.AtPrime o) z) ∈
        maximalIdeal (Completion (Localization.AtPrime o)) := by
  have h1 : algebraMap A (Localization.AtPrime o) z ∈ maximalIdeal (Localization.AtPrime o) := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime o) o]
    exact hz
  exact map_nonunit (algebraMap (Localization.AtPrime o) (Completion (Localization.AtPrime o))) _ h1

private theorem glue_vertexMap_mem (o : Ideal (vertexAlgebra x Y N n)) [o.IsPrime]
    [IsNoetherianRing (vertexAlgebra x Y N n)] (z : vertexAlgebra x Y N n) (hz : z ∈ o) :
    vertexMap o z ∈ maximalIdeal (Completion (Localization.AtPrime o)) :=
  glue_completion_mem o z hz

private theorem glue_coeff_comp_C_mul_X {A : Type*} [CommRing A] (q : Polynomial A) (c : A)
    (l : ℕ) : (q.comp (Polynomial.C c * Polynomial.X)).coeff l = q.coeff l * c ^ l := by
  classical
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, add_mul]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

private theorem glue_scaled {V W K L : Type*} [CommRing V] [CommRing W] [Field K] [Field L]
    (Λ : K →+* L) (ψ : V →+* K) (ι : W →+* L) (θ : V → W) (hψ : ∀ a, Λ (ψ a) = ι (θ a))
    (z : W) (τ : K) (hτ : Λ τ = ι z) (hz : ι z ≠ 0) (N μ : ℕ) (P : Polynomial V)
    (Q : Polynomial W) (hP : P.natDegree ≤ μ) (hQ : Q.natDegree ≤ μ)
    (hPQ : ∀ l ≤ μ, θ (P.coeff l) = z ^ (N * (μ - l)) * Q.coeff l) (χ : Polynomial K)
    (hcp : Polynomial.C (τ ^ (N * μ)) * χ = (P.map ψ).comp (Polynomial.C (τ ^ N) * Polynomial.X)) :
    χ.map Λ = Q.map ι := by
  have hkey : ((P.map ψ).map Λ).comp (Polynomial.C (ι z ^ N) * Polynomial.X) =
      Polynomial.C (ι z ^ (N * μ)) * Q.map ι := by
    ext l
    rw [glue_coeff_comp_C_mul_X, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_map]
    by_cases hl : l ≤ μ
    · rw [hψ, hPQ l hl, map_mul, map_pow, ← pow_mul,
        show N * μ = N * (μ - l) + N * l by rw [← mul_add, Nat.sub_add_cancel hl], pow_add]
      ring
    · have ha : P.coeff l = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hb : Q.coeff l = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ha, hb]
      simp
  have h1 := congrArg (Polynomial.map Λ) hcp
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, show Λ (τ ^ (N * μ)) = ι z ^ (N * μ) by rw [map_pow, hτ],
    show Λ (τ ^ N) = ι z ^ N by rw [map_pow, hτ], hkey] at h1
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hz)) h1

private theorem glue_vertexRToE_T
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) :
    vertexRToE x Y N n φ hY (weightedReesT (ResidueField (Completion O)) (Fin f) n) =
      vertexToE x Y N n (vertexT x Y N n) := by
  apply Subtype.ext
  rw [vertexRToE_apply, vertexToE_apply]
  change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
  rw [vertexReesMap_single, map_one]
  simp only [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom,
    AddMonoidAlgebra.map_single]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem glue_vertexRToE_Y
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) (s : Fin e) :
    vertexRToE x Y N n φ hY (weightedReesY (ResidueField (Completion O)) (Fin f) n s) =
      vertexToE x Y N n (vertexY x Y N n s) := by
  apply Subtype.ext
  rw [vertexRToE_apply, vertexToE_apply]
  change vertexReesMap φ (LaurentPolynomial.C (MvPowerSeries.X (Sum.inl s)) *
    LaurentPolynomial.T (-(n s : ℤ))) = _
  rw [← LaurentPolynomial.single_eq_C_mul_T, vertexReesMap_single, hY]
  simp only [vertexY, Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  rfl

private theorem glue_vertexRToE_U
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t)) (t : Fin f) :
    vertexRToE x Y N n φ hY (weightedReesU (ResidueField (Completion O)) (Fin f) n t) =
      vertexToE x Y N n (algebraMap O (vertexAlgebra x Y N n) (u t)) := by
  apply Subtype.ext
  rw [vertexRToE_apply, vertexToE_apply]
  change vertexReesMap φ (AddMonoidAlgebra.single 0 (MvPowerSeries.X (Sum.inr t))) = _
  rw [vertexReesMap_single, hu]
  change _ = AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (Completion O))
    (AddMonoidAlgebra.single 0 (u t))
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  rfl

private theorem glue_vertexToE_X (i : Fin m) :
    vertexToE x Y N n (vertexX x Y N n i) =
      vertexX (fun i => algebraMap O (Completion O) (x i))
        (fun j => algebraMap O (Completion O) (Y j)) N n i := by
  apply Subtype.ext
  rw [vertexToE_apply]
  simp only [vertexX, Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  rfl

private theorem glue_vertexReesMap_coeff
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (q : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))) (k : ℤ) :
    (vertexReesMap φ q).coeff (fun _ => k) = φ (q.coeff k) := by
  classical
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  | single k' a =>
    rw [vertexReesMap_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : k' = k
    · subst h; simp
    · have h' : (fun _ : Fin 1 => k') ≠ fun _ => k := fun h'' => h (congrFun h'' 0)
      rw [if_neg h, if_neg h', map_zero]

private theorem glue_vertexRToE_injective
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : Function.Injective φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) :
    Function.Injective (vertexRToE x Y N n φ hY) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have h0 : vertexReesMap φ r.1 = 0 := by
    rw [← vertexRToE_apply x Y N n φ hY r, hr]
    rfl
  apply Subtype.ext
  change r.1 = 0
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun k => ?_
  have hk := congrArg (fun z : Laurent (Completion O) 1 => z.coeff (fun _ => k)) h0
  simp only [glue_vertexReesMap_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hk
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact hφ (by rw [hk, map_zero])

end GlueHelpers

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]
  {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

set_option maxHeartbeats 4000000 in

theorem vertex_projection (g : Gauge (d + 2)) (hg : g.Good p) (hO : EFTLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hμ : 1 < mu O) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N)
    (o : Ideal (vertexAlgebra x Y N n)) [o.IsPrime]
    (ho : o = Ideal.span (Set.range (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪
      {vertexT x Y N n} ∪ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n)))
    [IsNoetherianRing (vertexAlgebra x Y N n)] :
    ∃ (φ : MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o))) →+*
        Completion (Localization.AtPrime o))
      (F : MonicSystem (MvPowerSeries (Option (Fin e ⊕ Fin f))
        (ResidueField (Completion (Localization.AtPrime o)))) (Fin m))
      (F₀ : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f)
        (ResidueField (Completion (Localization.AtPrime o)))) (Fin m)),
      IsProjection (Completion (Localization.AtPrime o)) φ ∧
      φ (MvPowerSeries.X none) = vertexMap o (vertexT x Y N n) ∧
      (∀ j, φ (MvPowerSeries.X (some (Sum.inl j))) = vertexMap o (vertexY x Y N n j)) ∧
      (∀ t, φ (MvPowerSeries.X (some (Sum.inr t))) =
        vertexMap o (algebraMap O (vertexAlgebra x Y N n) (u t))) ∧
      Function.Surjective (MvPolynomial.eval₂Hom φ fun i => vertexMap o (vertexX x Y N n i)) ∧
      IsCharacteristicSystem (Completion (Localization.AtPrime o)) φ
        (fun i => vertexMap o (vertexX x Y N n i)) F ∧
      F.Admissible 0 (Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N)) ∧
      projectionRank (Completion (Localization.AtPrime o)) φ = mu O ∧
      F₀.IsOptimal g 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) ∧
      F.map (weightedReesEps (ResidueField (Completion (Localization.AtPrime o))) (Fin e) (Fin f)) =
        F₀.initialSystem (vertexWeightZero n N) := by
  classical
  obtain ⟨φV, F, hred, hY, hu, hsurj, hchar, hopt, hrank⟩ :=
    vertex_lift_projection x Y u N n g hg hO hN hL
  have hD : IsClassDD (Completion O) := isClassDD_completion p hO
  have htf := LocalInvariant.admissibleFacts_isTorsionFreeVia hD hred.isProjection
  have hn : ∀ j, 0 < n j := fun j => by
    have h := (hL.1 j).1
    have : (0 : ℚ) < n j := by
      by_contra hle
      push Not at hle
      have : (n j : ℚ) / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
      linarith
    exact_mod_cast this
  have hm := hL.2.1
  have ho' : o = vertexIdealO x Y u N n := ho
  letI : Algebra (weightedReesRing (ResidueField (Completion O)) (Fin f) n) (vertexAlgebraE x Y N n) :=
    (vertexRToE x Y N n φV hY).toAlgebra
  have hfin := vertexRees_finite x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn
  have hadj := vertexRees_adjoin_eq_top x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn
  obtain ⟨hrk, hcp⟩ := vertexRees_rank_charpoly x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn
  obtain ⟨Ψ, hΨ⟩ := vertex_completion_tensor x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn hm o ho'
  obtain ⟨χ, hχT, hχY, hχU, hχV⟩ :=
    weightedRees_adicCompletion_equiv (κ := ResidueField (Completion O)) (υ := Fin f) (e := n) hn
  obtain ⟨G, hGdeg, hG⟩ := vertex_scaled_exists n N hN F hopt.1
  obtain ⟨hGadm, hGinit⟩ := vertex_scaled_admissible_initialSystem n N hN F hopt.1 G hGdeg hG
  letI : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :=
    NoZeroDivisors.to_isDomain _
  haveI hRnoeth : IsNoetherianRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n) :=
    weightedReesRing_isNoetherianRing (Fin f)
  haveI := hfin
  have hRE : Function.Injective (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (vertexAlgebraE x Y N n)) :=
    glue_vertexRToE_injective x Y N n φV hred.isProjection.injective hY
  have hI : weightedReesIdeal (ResidueField (Completion O)) (Fin f) n ≠ ⊤ := by
    intro h
    have h1 : (1 : weightedReesRing (ResidueField (Completion O)) (Fin f) n) ∈
        weightedReesIdeal (ResidueField (Completion O)) (Fin f) n := h ▸ Submodule.mem_top
    have := weightedReesPhi_constantCoeff h1
    simp at this
  have htm : ∀ r : weightedReesRing (ResidueField (Completion O)) (Fin f) n,
      (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n)) r ⊗ₜ[weightedReesRing
            (ResidueField (Completion O)) (Fin f) n] (1 : vertexAlgebraE x Y N n)) =
        (1 : AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n)) ⊗ₜ[weightedReesRing
            (ResidueField (Completion O)) (Fin f) n] vertexRToE x Y N n φV hY r := fun r => by
    rw [glue_algebraMap_tmul, RingHom.algebraMap_toAlgebra]
  have hmem : ∀ z ∈ vertexIdealO x Y u N n, vertexMap o z ∈ maximalIdeal (Completion (Localization.AtPrime o)) := by
    intro z hz
    rw [← ho'] at hz
    exact glue_vertexMap_mem x Y N n o z hz
  have hT : Ψ (χ.symm (MvPowerSeries.X none) ⊗ₜ 1) = vertexMap o (vertexT x Y N n) := by
    rw [show χ.symm (MvPowerSeries.X none) = AdicCompletion.of _ _
      (weightedReesT (ResidueField (Completion O)) (Fin f) n) from (χ.symm_apply_eq.mpr hχT.symm)]
    rw [show AdicCompletion.of _ _ (weightedReesT (ResidueField (Completion O)) (Fin f) n) =
      algebraMap _ _ (weightedReesT (ResidueField (Completion O)) (Fin f) n) from rfl, htm,
      glue_vertexRToE_T, hΨ]
  have hYv : ∀ s, Ψ (χ.symm (MvPowerSeries.X (some (Sum.inl s))) ⊗ₜ 1) =
      vertexMap o (vertexY x Y N n s) := fun s => by
    rw [show χ.symm (MvPowerSeries.X (some (Sum.inl s))) = AdicCompletion.of _ _
      (weightedReesY (ResidueField (Completion O)) (Fin f) n s) from (χ.symm_apply_eq.mpr (hχY s).symm)]
    rw [show AdicCompletion.of _ _ (weightedReesY (ResidueField (Completion O)) (Fin f) n s) =
      algebraMap _ _ (weightedReesY (ResidueField (Completion O)) (Fin f) n s) from rfl, htm,
      glue_vertexRToE_Y, hΨ]
  have hUv : ∀ t, Ψ (χ.symm (MvPowerSeries.X (some (Sum.inr t))) ⊗ₜ 1) =
      vertexMap o (algebraMap O (vertexAlgebra x Y N n) (u t)) := fun t => by
    rw [show χ.symm (MvPowerSeries.X (some (Sum.inr t))) = AdicCompletion.of _ _
      (weightedReesU (ResidueField (Completion O)) (Fin f) n t) from (χ.symm_apply_eq.mpr (hχU t).symm)]
    rw [show AdicCompletion.of _ _ (weightedReesU (ResidueField (Completion O)) (Fin f) n t) =
      algebraMap _ _ (weightedReesU (ResidueField (Completion O)) (Fin f) n t) from rfl, htm,
      glue_vertexRToE_U x Y u N n φV hY hu, hΨ]
  have hXv : ∀ i, Ψ (1 ⊗ₜ vertexX (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n i) = vertexMap o (vertexX x Y N n i) := fun i => by
    rw [← glue_vertexToE_X, hΨ]
  have hX : ∀ s, Ψ (χ.symm (MvPowerSeries.X s) ⊗ₜ 1) ∈
      maximalIdeal (Completion (Localization.AtPrime o)) := by
    rintro (_ | s | t)
    · rw [hT]
      exact hmem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl))))
    · rw [hYv]
      exact hmem _ (Ideal.subset_span (Or.inr ⟨s, rfl⟩))
    · rw [hUv]
      exact hmem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨t, rfl⟩))))
  have hxm : ∀ i, Ψ (1 ⊗ₜ vertexX (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n i) ∈
        maximalIdeal (Completion (Localization.AtPrime o)) := fun i => by
    rw [hXv]
    exact hmem _ (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
  obtain ⟨j, φ, hφj, hproj, hsurj', hrank', hcp'⟩ :=
    projection_of_completedTensor hRE _ hI χ Ψ _ hadj hX hxm

  let αs : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) ≃+*
      MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime o))) :=
    RingEquiv.ofRingHom (MvPowerSeries.map j.toRingHom) (MvPowerSeries.map j.symm.toRingHom)
      (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
      (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
  have hαs : αs.toRingHom = MvPowerSeries.map j.toRingHom := rfl
  have hc0 : ∀ {τ : Type} (h : MvPowerSeries τ (ResidueField (Completion O)) →+*
      MvPowerSeries τ (ResidueField (Completion (Localization.AtPrime o)))),
      (fun i : Fin m => h ((0 : Fin m → MvPowerSeries τ (ResidueField (Completion O))) i)) = 0 :=
    fun h => funext fun i => by simp
  refine ⟨φ, G.map (MvPowerSeries.map j.toRingHom), F.map (MvPowerSeries.map j.toRingHom), hproj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hφj (MvPowerSeries.X none)
    rw [MvPowerSeries.map_X] at h1
    rw [h1, hT]
  · intro s
    have h1 := hφj (MvPowerSeries.X (some (Sum.inl s)))
    rw [MvPowerSeries.map_X] at h1
    rw [h1, hYv]
  · intro t
    have h1 := hφj (MvPowerSeries.X (some (Sum.inr t)))
    rw [MvPowerSeries.map_X] at h1
    rw [h1, hUv]
  · have e1 : (fun i => vertexMap o (vertexX x Y N n i)) = fun i => Ψ (1 ⊗ₜ vertexX
        (fun i => algebraMap O (Completion O) (x i)) (fun j => algebraMap O (Completion O) (Y j)) N n i) :=
      funext fun i => (hXv i).symm
    rw [e1]
    exact hsurj'
  · refine ⟨?_, fun i => ?_⟩
    · rw [MonicSystem.map_deg, hGdeg, hrank', hrk]
    · letI : IsDomain (MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o)))) := NoZeroDivisors.to_isDomain _
      haveI : IsHausdorff (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n) := by
        refine ⟨fun z hz => ?_⟩
        have hmem' : z ∈ ⨅ k : ℕ, weightedReesIdeal (ResidueField (Completion O)) (Fin f) n ^ k := by
          refine (Submodule.mem_iInf _).2 fun k => ?_
          have := hz k
          rw [SModEq.zero] at this
          simpa using this
        rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ hI, Ideal.mem_bot] at hmem'
      have hinjR : Function.Injective (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
            (weightedReesRing (ResidueField (Completion O)) (Fin f) n))) :=
        AdicCompletion.of_injective _ _
      let αo : MvPowerSeries (Option (Fin e ⊕ Fin f)) (ResidueField (Completion O)) ≃+*
          MvPowerSeries (Option (Fin e ⊕ Fin f)) (ResidueField (Completion (Localization.AtPrime o))) :=
        RingEquiv.ofRingHom (MvPowerSeries.map j.toRingHom) (MvPowerSeries.map j.symm.toRingHom)
          (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
          (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
      have hinj : Function.Injective ((algebraMap (MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o)))) (FractionRing (MvPowerSeries
            (Option (Fin e ⊕ Fin f)) (ResidueField (Completion (Localization.AtPrime o)))))).comp
          ((MvPowerSeries.map j.toRingHom).comp (χ.toRingHom.comp
            (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
              (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
                (weightedReesRing (ResidueField (Completion O)) (Fin f) n)))))) :=
        (IsFractionRing.injective _ _).comp (αo.injective.comp (χ.injective.comp hinjR))
      have hΛ := fun r => IsFractionRing.lift_algebraMap (K := FractionRing
        (weightedReesRing (ResidueField (Completion O)) (Fin f) n)) hinj r
      rw [← hXv i, hcp' _ hΛ i]
      have ht0 : algebraMap (MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o)))) (FractionRing (MvPowerSeries
            (Option (Fin e ⊕ Fin f)) (ResidueField (Completion (Localization.AtPrime o)))))
              (MvPowerSeries.X none) ≠ 0 := by
        intro h
        have h2 := (IsFractionRing.injective _ _) (h.trans (map_zero _).symm)
        have h3 := congrArg (MvPowerSeries.coeff (Finsupp.single none 1)) h2
        simp at h3
      rw [MonicSystem.map_f]
      refine (glue_scaled _ _ _ (fun a => MvPowerSeries.map j.toRingHom
          (MvPowerSeries.subst (weightedReesSubstVars (ResidueField (Completion O)) (Fin f) n) a))
        (fun a => ?_) (MvPowerSeries.X none) _ ?_ ht0 N F.deg (F.f i) ((G.f i).map
          (MvPowerSeries.map j.toRingHom)) (F.natDegree_eq i).le ?_ (fun l hl => ?_) _ (hcp i)).symm
      · rw [RingHom.comp_apply, hΛ]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [show χ (algebraMap _ _ (algebraMap _ (weightedReesRing (ResidueField (Completion O)) (Fin f) n) a)) =
          MvPowerSeries.subst (weightedReesSubstVars (ResidueField (Completion O)) (Fin f) n) a from hχV a]
      · rw [hΛ]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [show χ (algebraMap _ _ (weightedReesT (ResidueField (Completion O)) (Fin f) n)) =
          MvPowerSeries.X none from hχT, MvPowerSeries.map_X]
      · rw [Polynomial.natDegree_map_eq_of_injective αo.injective, G.natDegree_eq i, hGdeg]
      · rw [Polynomial.coeff_map, hG i l hl, map_mul, map_pow, MvPowerSeries.map_X]
  · obtain ⟨v', hvY, hvw, -, hv⟩ := G.transport_admissible_map j.toRingHom hGadm
    have hv' : v' = Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N) := by
      obtain ⟨Yv, wv, hP, hnn⟩ := v'
      simp only at hvY hvw
      subst hvw
      have : Yv = MvPowerSeries.X := by
        rw [hvY]
        funext s
        simp [Centre.standard]
      subst this
      rfl
    rw [hv', hc0] at hv
    exact hv
  · rw [hrank', hrk, hchar.deg_eq, hrank]
  · obtain ⟨v', hvY, hvw, -, hv⟩ := F.transport_admissible_map j.toRingHom hopt.1
    have hv' : v' = Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N) := by
      obtain ⟨Yv, wv, hP, hnn⟩ := v'
      simp only at hvY hvw
      subst hvw
      have : Yv = MvPowerSeries.X := by
        rw [hvY]
        funext s
        simp [Centre.standard]
      subst this
      rfl
    rw [hv', hc0] at hv
    refine ⟨hv, ?_⟩
    rw [← hαs, F.inv_map_ringEquiv αs (Equiv.refl _) g]
    exact hopt.2
  · have hcomm : (weightedReesEps (ResidueField (Completion (Localization.AtPrime o))) (Fin e) (Fin f)).comp
        (MvPowerSeries.map j.toRingHom) =
        (MvPowerSeries.map j.toRingHom).comp (weightedReesEps (ResidueField (Completion O)) (Fin e) (Fin f)) := by
      ext a b
      simp only [RingHom.comp_apply, weightedReesEps_coeff, MvPowerSeries.coeff_map]
    rw [MonicSystem.map_map, hcomm, ← MonicSystem.map_map, hGinit,
      MonicSystem.transport_initialSystem_map]

end Descent

end LargeCharacteristic

end
