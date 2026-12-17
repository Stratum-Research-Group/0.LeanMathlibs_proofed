import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Descent.GenericRankRees

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing LaurentPolynomial
open scoped TensorProduct

universe u v w

variable {B : Type u} [CommRing B] {D : GenericData B}
  {O : Type v} [CommRing O] [Algebra B O]
  {κ : Type w} [Field κ] {f : ℕ}

theorem genericRankRees_grMapA_mk (b : B) :
    D.grMapA (Ideal.Quotient.mk D.P b) = algebraMap B D.gr b :=
  rfl

theorem genericRankRees_mem_map_of_sum_tmul [Module.Flat B O] {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (h : Λ → D.gr)
    (hh : ∀ a : Λ → D.A, ∑ l, D.grMapA (a l) * h l = 0 → a = 0)
    (d : Λ → O) (hd : ∑ l, h l ⊗ₜ[B] d l = 0) (μ : Λ) :
    d μ ∈ D.P.map (algebraMap B O) := by
  let L : (Λ → D.A) →ₗ[B] D.gr :=
    { toFun := fun a => ∑ l, D.grMapA (a l) * h l
      map_add' := fun a b => by simp only [Pi.add_apply, RingHom.map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun b a => by
        simp only [Pi.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def (A := D.gr), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, map_mul, mul_assoc, Ideal.Quotient.algebraMap_eq,
          genericRankRees_grMapA_mk] }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun a ha => hh a ha
  have hLt := Module.Flat.rTensor_preserves_injective_linearMap (M := O) L hL
  have hsingle : ∀ l, L (Pi.single l 1) = h l := by
    intro l
    change ∑ k, D.grMapA ((Pi.single l (1 : D.A) : Λ → D.A) k) * h k = h l
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, zero_mul])
      (fun hl => absurd (Finset.mem_univ l) hl), Pi.single_eq_same, map_one, one_mul]
  have hz : (∑ l, (Pi.single l 1 : Λ → D.A) ⊗ₜ[B] d l) = 0 := by
    apply hLt
    rw [map_sum (LinearMap.rTensor O L), (LinearMap.rTensor O L).map_zero]
    simp only [LinearMap.rTensor_tmul, hsingle]
    exact hd
  have hp := congrArg ((LinearMap.proj μ : (Λ → D.A) →ₗ[B] D.A).rTensor O) hz
  rw [map_sum ((LinearMap.proj μ : (Λ → D.A) →ₗ[B] D.A).rTensor O),
    map_zero ((LinearMap.proj μ : (Λ → D.A) →ₗ[B] D.A).rTensor O)] at hp
  simp only [LinearMap.rTensor_tmul, LinearMap.proj_apply] at hp
  rw [Finset.sum_eq_single μ (fun k _ hk => by rw [Pi.single_eq_of_ne' hk, TensorProduct.zero_tmul])
    (fun hl => absurd (Finset.mem_univ μ) hl), Pi.single_eq_same] at hp
  have hq := congrArg (TensorProduct.quotTensorEquivQuotSMul O D.P) hp
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
    Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at hq
  exact hq

theorem genericRankRees_E_coeff_mem {y : Laurent O 1} (hy : y ∈ genericRankRees_E D O) :
    ∀ l : Fin 1 → ℤ, l 0 < 0 → y.coeff l ∈ D.P.map (algebraMap B O) := by
  classical
  have hsingle : ∀ (m : Fin 1 → ℤ) (c : O), (m 0 < 0 → c ∈ D.P.map (algebraMap B O)) →
      ∀ l : Fin 1 → ℤ, l 0 < 0 →
        (AddMonoidAlgebra.single m c : Laurent O 1).coeff l ∈ D.P.map (algebraMap B O) := by
    intro m c hc l hl
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact hc hl
    · exact zero_mem _
  have hx : ∀ i, algebraMap B O (D.x i) ∈ D.P.map (algebraMap B O) := fun i =>
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  have hY : ∀ j, algebraMap B O (D.Y j) ∈ D.P.map (algebraMap B O) := fun j =>
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  induction hy using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine hsingle _ _ (fun h => ?_)
      simp at h
    · exact hsingle _ _ (fun _ => hx i)
    · exact hsingle _ _ (fun _ => hY j)
  | algebraMap d =>
    rw [genericRankVertex_algebraMap]
    refine hsingle _ _ (fun h => ?_)
    simp at h
  | add x y _ _ hx' hy' =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx' l hl) (hy' l hl)
  | mul x y _ _ hx' hy' =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.finsuppSum_mem _ _ _ _ fun a _ => Submodule.finsuppSum_mem _ _ _ _ fun c _ => ?_
    split_ifs with h
    · have h0 : a 0 + c 0 = l 0 := by rw [← h]; rfl
      rcases lt_or_ge (a 0) 0 with ha | ha
      · exact Ideal.mul_mem_right _ _ (hx' a ha)
      · exact Ideal.mul_mem_left _ _ (hy' c (by omega))
    · exact zero_mem _

section Kappa

variable (D κ f) in

def genericRankRees_pi0 : MvPowerSeries (Fin D.e ⊕ Fin f) κ →+* MvPowerSeries (Fin f) κ :=
  MvPolynomial.constantCoeff.comp
    ((Classical.choose (weightedRees_quotient_T_equiv (κ := κ) (υ := Fin f) D.n_pos)).toRingHom.comp
      ((Ideal.Quotient.mk _).comp (algebraMap _ (weightedReesRing κ (Fin f) D.n))))

theorem genericRankRees_pi0_coeff (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) (n : Fin f →₀ ℕ) :
    MvPowerSeries.coeff n (genericRankRees_pi0 D κ f w) =
      MvPowerSeries.coeff (Finsupp.mapDomain Sum.inr n) w := by
  have hspec := (Classical.choose_spec
    (weightedRees_quotient_T_equiv (κ := κ) (υ := Fin f) D.n_pos)).2 0 w
    (algebraMap _ (weightedReesRing κ (Fin f) D.n) w) (by
      rw [Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
      simp [T_zero]) 0
  rw [if_pos (by simp)] at hspec
  simp only [genericRankRees_pi0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [MvPolynomial.constantCoeff_eq, hspec]
  show MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl 0 + Finsupp.mapDomain Sum.inr n) w = _
  rw [Finsupp.mapDomain_zero, zero_add]

variable (D κ f) in

def genericRankRees_ren : MvPowerSeries (Fin f) κ →+* MvPowerSeries (Fin D.e ⊕ Fin f) κ :=
  (MvPowerSeries.rename (R := κ) (⇑(Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f))).toRingHom

theorem genericRankRees_ren_coeff (a : MvPowerSeries (Fin f) κ) (n : Fin f →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain Sum.inr n) (genericRankRees_ren D κ f a) =
      MvPowerSeries.coeff n a := by
  have := MvPowerSeries.coeff_embDomain_rename (R := κ)
    (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f) a n
  rw [Finsupp.embDomain_eq_mapDomain] at this
  exact this

theorem genericRankRees_pi0_ren (a : MvPowerSeries (Fin f) κ) :
    genericRankRees_pi0 D κ f (genericRankRees_ren D κ f a) = a := by
  ext n
  rw [genericRankRees_pi0_coeff, genericRankRees_ren_coeff]

theorem genericRankRees_pi0_X (j : Fin D.e) :
    genericRankRees_pi0 D κ f (MvPowerSeries.X (Sum.inl j)) = 0 := by
  ext n
  rw [genericRankRees_pi0_coeff, MvPowerSeries.coeff_X, if_neg, map_zero]
  intro h
  have h1 := congrArg (fun c : Fin D.e ⊕ Fin f →₀ ℕ => c (Sum.inl j)) h
  simp only [Finsupp.single_eq_same] at h1
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h1
  exact zero_ne_one h1

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

theorem exists_prime :
    ∃ Q : Ideal O, Q.IsPrime ∧ D.P.map (algebraMap B O) ≤ Q ∧
      ∀ w, Z.ψ w ∈ Q → genericRankRees_pi0 D κ f w = 0 := by
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  have : IsDomain (MvPowerSeries (Fin f) κ) := NoZeroDivisors.to_isDomain _
  have : (RingHom.ker (genericRankRees_pi0 D κ f)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker (genericRankRees_pi0 D κ f)) (⊥ : Ideal O) (by
      intro w hw
      rw [Ideal.mem_comap, Ideal.mem_bot] at hw
      rw [show w = 0 from Z.injective (hw.trans (map_zero _).symm)]
      exact zero_mem _)
  have hmem : ∀ w, Z.ψ w ∈ Q → genericRankRees_pi0 D κ f w = 0 := by
    intro w hw
    have : w ∈ Q.under (MvPowerSeries (Fin D.e ⊕ Fin f) κ) := hw
    rw [hQc] at this
    exact this
  refine ⟨Q, hQ, ?_, hmem⟩
  have hYQ : ∀ j, algebraMap B O (D.Y j) ∈ Q := fun j => by
    rw [← Z.map_X]
    have : MvPowerSeries.X (Sum.inl j) ∈ Q.under (MvPowerSeries (Fin D.e ⊕ Fin f) κ) := by
      rw [hQc]
      exact genericRankRees_pi0_X j
    exact this
  have hwm : ∀ l : ℕ, 1 ≤ l → ∀ c ∈ weightedMonomialIdeal (fun j => algebraMap B O (D.Y j))
      (fun j => (D.n j : ℝ) / D.N) l, c ∈ Q := by
    intro l hl c hc
    unfold weightedMonomialIdeal at hc
    refine (Submodule.span_le.mpr ?_ : _ ≤ Q) hc
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hb
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    exact Q.mul_mem_right _ (Q.pow_mem_of_mem (hYQ j) _ (Nat.pos_of_ne_zero hj))
  have hxQ : ∀ i, algebraMap B O (D.x i) ∈ Q := fun i => by
    apply hQ.mem_of_pow_mem D.μ
    have hrel := congrArg (algebraMap B O) (D.relation i)
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at hrel
    rw [eq_neg_of_add_eq_zero_left hrel]
    refine Q.neg_mem (Q.sum_mem fun l hl => Q.mul_mem_right _ ?_)
    rw [Finset.mem_Icc] at hl
    exact hwm l hl.1 _ (genericRankRees_weightedMonomialIdeal_map _ _ _ _ (D.c_mem i l hl.1 hl.2))
  rw [Ideal.map_le_iff_le_comap, GenericData.P, Ideal.span_le]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact hxQ i
  · exact hYQ j

theorem eq_zero_of_mem (a : MvPowerSeries (Fin f) κ)
    (ha : Z.ψ (genericRankRees_ren D κ f a) ∈ D.P.map (algebraMap B O)) : a = 0 := by
  obtain ⟨Q, _, hJQ, hQ⟩ := Z.exists_prime
  have := hQ _ (hJQ ha)
  rwa [genericRankRees_pi0_ren] at this

include Z in
theorem map_ne_top : D.P.map (algebraMap B O) ≠ ⊤ := by
  intro h
  obtain ⟨Q, hQ, hJQ, _⟩ := Z.exists_prime
  exact hQ.ne_top (top_le_iff.mp (h ▸ hJQ))

theorem sub_mem (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    Z.ψ w - Z.ψ (genericRankRees_ren D κ f (genericRankRees_pi0 D κ f w)) ∈
      D.P.map (algebraMap B O) := by
  classical
  let _ := Z.algebraE
  set h := w - genericRankRees_ren D κ f (genericRankRees_pi0 D κ f w) with hdef
  have hh : ∀ c, MvPowerSeries.coeff c h ≠ 0 → ∃ s, c (Sum.inl s) ≠ 0 := by
    intro c hc
    by_contra hall
    push Not at hall
    apply hc
    have hcn : c = Finsupp.mapDomain Sum.inr
        (c.comapDomain Sum.inr Sum.inr_injective.injOn) := by
      ext x
      rcases x with s | t
      · rw [hall s, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.comapDomain_apply]
    rw [hdef, map_sub, hcn, genericRankRees_ren_coeff, genericRankRees_pi0_coeff, sub_self]
  have hT := weightedRees_algebraMap_mem_span_T D.n_pos hh
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hT
  have hE := congrArg (fun z => ((Z.toE z : genericRankRees_E D O) : Laurent O 1)) hr
  simp only [map_mul, toE_T, toE_algebraMap, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at hE
  have hc := congrArg (fun y : Laurent O 1 => y.coeff 0) hE
  rw [genericRankVertex_algebraMap] at hc
  unfold Laurent.monomial at hc
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
  rw [← map_sub, ← hc]
  change (((Z.toE r : genericRankRees_E D O) : Laurent O 1) * Laurent.tau 0).coeff 0 ∈ _
  rw [genericRankVertex_tau_eq]
  unfold Laurent.monomial
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (fun _ => -1), mul_one]
  · exact genericRankRees_E_coeff_mem (Z.toE r).2 _ (by norm_num)
  · intro m' _
    constructor
    · intro hm
      funext i
      have := congrFun hm i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      omega
    · rintro rfl
      funext i
      simp

end FiniteProjection

end Kappa

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

def kappaMap : MvPowerSeries (Fin f) κ →+* O ⧸ D.P.map (algebraMap B O) :=
  (Ideal.Quotient.mk _).comp (Z.ψ.comp (genericRankRees_ren D κ f))

theorem kappaMap_bijective : Function.Bijective Z.kappaMap := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    exact Z.eq_zero_of_mem a (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  · intro y
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := Z.surjective d
    refine ⟨genericRankRees_pi0 D κ f (MvPolynomial.constantCoeff p), ?_⟩
    have h1 : (Ideal.Quotient.mk (D.P.map (algebraMap B O))).comp
        (MvPolynomial.eval₂Hom Z.ψ fun i => algebraMap B O (D.x i)) =
        ((Ideal.Quotient.mk _).comp Z.ψ).comp MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro w
        simp
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X,
          map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
    have h2 := congrArg (fun φ => φ p) h1
    simp only [RingHom.comp_apply] at h2
    show (Ideal.Quotient.mk _) (Z.ψ (genericRankRees_ren D κ f _)) =
      (Ideal.Quotient.mk _) ((MvPolynomial.eval₂Hom Z.ψ _) p)
    rw [h2, Ideal.Quotient.eq, ← neg_sub]
    exact neg_mem (Z.sub_mem _)

def kappaEquiv : MvPowerSeries (Fin f) κ ≃+* O ⧸ D.P.map (algebraMap B O) :=
  RingEquiv.ofBijective _ Z.kappaMap_bijective

def alpha : D.A →+* MvPowerSeries (Fin f) κ :=
  Z.kappaEquiv.symm.toRingHom.comp
    (Ideal.quotientMap (D.P.map (algebraMap B O)) (algebraMap B O) Ideal.le_comap_map)

theorem alpha_spec (b : B) :
    Z.ψ (genericRankRees_ren D κ f (Z.alpha (Ideal.Quotient.mk D.P b))) - algebraMap B O b ∈
      D.P.map (algebraMap B O) := by
  have h : Z.kappaMap (Z.alpha (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk _ (algebraMap B O b) := by
    change Z.kappaEquiv (Z.kappaEquiv.symm _) = _
    rw [RingEquiv.apply_symm_apply, Ideal.quotientMap_mk]
  exact Ideal.Quotient.eq.mp h

include Z in

theorem comap_le [Module.Flat B O] [D.P.IsPrime] :
    (D.P.map (algebraMap B O)).comap (algebraMap B O) ≤ D.P := by
  intro b hb
  by_contra hbP
  have hA : (Ideal.Quotient.mk D.P b) ≠ 0 := fun h => hbP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let mb : D.A →ₗ[B] D.A := LinearMap.mulLeft B (Ideal.Quotient.mk D.P b)
  have hinj : Function.Injective mb := fun x y h => mul_left_cancel₀ hA h
  have hinjT := Module.Flat.rTensor_preserves_injective_linearMap (M := O) mb hinj
  have h1 : mb.rTensor O ((1 : D.A) ⊗ₜ[B] (1 : O)) = 0 := by
    rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one]
    apply (TensorProduct.quotTensorEquivQuotSMul O D.P).injective
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, LinearEquiv.map_zero,
      Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map, Algebra.smul_def, mul_one]
    exact hb
  have h2 : (1 : D.A) ⊗ₜ[B] (1 : O) = 0 := hinjT (h1.trans (mb.rTensor O).map_zero.symm)
  have h3 := congrArg (TensorProduct.quotTensorEquivQuotSMul O D.P) h2
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, LinearEquiv.map_zero,
    Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at h3
  exact Z.map_ne_top ((Ideal.eq_top_iff_one _).mpr h3)

theorem alpha_injective [Module.Flat B O] [D.P.IsPrime] : Function.Injective Z.alpha :=
  Z.kappaEquiv.symm.injective.comp (Ideal.quotientMap_injective' Z.comap_le)

end FiniteProjection

end GenericData

end Descent

end LargeCharacteristic

end
