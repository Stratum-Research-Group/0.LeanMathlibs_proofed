import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Descent.GenericRankQuotient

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

theorem genericRankRees_reesMap_T :
    genericRankRees_reesMap D O (vertexT D.x D.Y D.N D.n) = FiniteProjection.tauE D O := by
  apply Subtype.ext
  change genericRankRees_mapB (Laurent.tau 0) = Laurent.tau 0
  unfold Laurent.tau
  rw [genericRankRees_mapB_monomial, map_one]

theorem genericRankRees_reesMap_Y (j : Fin D.e) :
    genericRankRees_reesMap D O (vertexY D.x D.Y D.N D.n j) = FiniteProjection.yE D O j :=
  Subtype.ext (genericRankRees_mapB_monomial _ _)

theorem genericRankRees_reesMap_X (i : Fin D.m) :
    genericRankRees_reesMap D O (vertexX D.x D.Y D.N D.n i) = FiniteProjection.xE D O i :=
  Subtype.ext (genericRankRees_mapB_monomial _ _)

theorem genericRankRees_reesMap_algebraMap (b : B) :
    genericRankRees_reesMap D O (algebraMap B D.rees b) =
      algebraMap O (genericRankRees_E D O) (algebraMap B O b) := by
  apply Subtype.ext
  change genericRankRees_mapB (algebraMap B (Laurent B 1) b) = algebraMap O (Laurent O 1) _
  rw [genericRankVertex_algebraMap, genericRankRees_mapB_monomial, genericRankVertex_algebraMap]

variable (D κ f) in

abbrev genericRankRees_S : Type w :=
  weightedReesRing κ (Fin f) D.n ⧸ Ideal.span {weightedReesT κ (Fin f) D.n}

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

abbrev idealT : Ideal (genericRankRees_E D O) :=
  letI := Z.algebraE
  (Ideal.span {weightedReesT κ (Fin f) D.n}).map
    (algebraMap (weightedReesRing κ (Fin f) D.n) (genericRankRees_E D O))

theorem idealT_eq : Z.idealT = Ideal.span {tauE D O} := by
  let _ := Z.algebraE
  simp only [idealT, Ideal.map_span, Set.image_singleton]
  congr 2
  exact Z.toE_T

theorem tauE_mem : tauE D O ∈ Z.idealT := by
  rw [idealT_eq]
  exact Ideal.mem_span_singleton_self _

theorem algebraMap_mem_idealT (d : O) (hd : d ∈ D.P.map (algebraMap B O)) :
    algebraMap O (genericRankRees_E D O) d ∈ Z.idealT := by
  have : D.P.map (algebraMap B O) ≤ Z.idealT.comap (algebraMap O (genericRankRees_E D O)) := by
    rw [Ideal.map_le_iff_le_comap, GenericData.P, Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · change algebraMap O _ (algebraMap B O (D.x i)) ∈ Z.idealT
      rw [algebraMap_x]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ Z.tauE_mem _ D.N_pos)
    · change algebraMap O _ (algebraMap B O (D.Y j)) ∈ Z.idealT
      rw [algebraMap_Y]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ Z.tauE_mem _ (D.n_pos j))
  exact this hd

@[instance_reducible]
def algebraM : Algebra (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) :=
  letI := Z.algebraE
  Ideal.Quotient.algebraQuotientMapQuotient

def theta : D.gr →+* genericRankRees_E D O ⧸ Z.idealT :=
  Ideal.quotientMap _ (genericRankRees_reesMap D O) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      genericRankRees_reesMap_T]
    exact Z.tauE_mem)

theorem theta_mk (r : D.rees) :
    Z.theta (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (genericRankRees_reesMap D O r) :=
  Ideal.quotientMap_mk

def omega : D.polyRing →+* genericRankRees_S D κ f :=
  (weightedReesBeta κ (Fin f) D.n).comp (MvPolynomial.map Z.alpha)

theorem omega_injective [Module.Flat B O] [D.P.IsPrime] : Function.Injective Z.omega :=
  weightedReesBeta_injective.comp (MvPolynomial.map_injective _ Z.alpha_injective)

theorem beta_C (c : MvPowerSeries (Fin f) κ) :
    weightedReesBeta κ (Fin f) D.n (MvPolynomial.C c) =
      Ideal.Quotient.mk _ (algebraMap _ (weightedReesRing κ (Fin f) D.n)
        (genericRankRees_ren D κ f c)) := by
  rw [weightedReesBeta, MvPolynomial.eval₂Hom_C]
  rfl

theorem beta_X (j : Fin D.e) :
    weightedReesBeta κ (Fin f) D.n (MvPolynomial.X j) =
      Ideal.Quotient.mk _ (weightedReesY κ (Fin f) D.n j) := by
  rw [weightedReesBeta, MvPolynomial.eval₂Hom_X']

theorem algebraMap_mk (r : weightedReesRing κ (Fin f) D.n) :
    letI := Z.algebraE
    algebraMap (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT)
      (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (Z.toE r) :=
  rfl

theorem algebraMap_omega (a : D.polyRing) :
    letI := Z.algebraE
    algebraMap (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) (Z.omega a) =
      Z.theta (D.grMap a) := by
  let _ := Z.algebraE
  have h : (algebraMap (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT)).comp Z.omega =
      Z.theta.comp D.grMap := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [RingHom.comp_apply, omega, MvPolynomial.map_C, beta_C, algebraMap_mk,
        toE_algebraMap, GenericData.grMap, MvPolynomial.eval₂Hom_C, genericRankRees_grMapA_mk]
      rw [← Ideal.Quotient.mk_algebraMap, theta_mk, genericRankRees_reesMap_algebraMap,
        Ideal.Quotient.eq, ← map_sub]
      exact Z.algebraMap_mem_idealT _ (Z.alpha_spec b)
    · intro j
      simp only [RingHom.comp_apply, omega, MvPolynomial.map_X, beta_X, algebraMap_mk, toE_Y,
        GenericData.grMap, MvPolynomial.eval₂Hom_X', theta_mk, genericRankRees_reesMap_Y]
  exact congrArg (fun φ => φ a) h

end FiniteProjection

variable (D O) in

def genericRankRees_jE : D.rees ⊗[B] O →+ genericRankRees_E D O where
  toFun ξ := ⟨genericRankRees_j D O ξ, genericRankRees_j_mem ξ⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem genericRankRees_jE_tmul (r : D.rees) (d : O) :
    genericRankRees_jE D O (r ⊗ₜ d) =
      genericRankRees_reesMap D O r * algebraMap O (genericRankRees_E D O) d :=
  Subtype.ext (genericRankRees_j_tmul r d)

theorem genericRankRees_grMap_monomial (c : Fin D.e →₀ ℕ) (a : D.A) :
    D.grMap (MvPolynomial.monomial c a) =
      D.grMapA a * Ideal.Quotient.mk _ (∏ j, vertexY D.x D.Y D.N D.n j ^ c j) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    map_prod]
  simp [GenericData.grMap, MvPolynomial.eval₂Hom_C]

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

theorem beta_monomial (c : Fin D.e →₀ ℕ) (a : MvPowerSeries (Fin f) κ) :
    weightedReesBeta κ (Fin f) D.n (MvPolynomial.monomial c a) =
      Ideal.Quotient.mk _ (algebraMap _ (weightedReesRing κ (Fin f) D.n)
        (genericRankRees_ren D κ f a) * ∏ j, weightedReesY κ (Fin f) D.n j ^ c j) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    beta_C, map_mul, map_prod]
  simp [beta_X]

theorem toE_mul_prod (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) (c : Fin D.e →₀ ℕ) :
    Z.toE (algebraMap _ (weightedReesRing κ (Fin f) D.n) w * ∏ j, weightedReesY κ (Fin f) D.n j ^ c j) =
      algebraMap O (genericRankRees_E D O) (Z.ψ w) * ∏ j, yE D O j ^ c j := by
  rw [map_mul, toE_algebraMap, map_prod]
  simp [toE_Y]

end FiniteProjection

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

set_option maxHeartbeats 850000 in
theorem theta_linearIndependent [Module.Flat B O] [D.P.IsPrime] {k : ℕ} (g : Fin k → D.gr)
    (hg : letI : Module D.polyRing D.gr := D.grAlgebra.toModule
      LinearIndependent D.polyRing g) :
    letI := Z.algebraM
    letI : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
    LinearIndependent (genericRankRees_S D κ f) (fun i => Z.theta (g i)) := by
  classical
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
  let _ : Module D.polyRing D.gr := D.grAlgebra.toModule
  rw [Fintype.linearIndependent_iff]
  intro s hs i0
  choose P hP using fun i => weightedReesBeta_surjective (κ := κ) (υ := Fin f) D.n_pos (s i)
  choose ρ hρ using fun i => Ideal.Quotient.mk_surjective (g i)
  set C : Finset (Fin D.e →₀ ℕ) := Finset.univ.biUnion fun i => (P i).support with hCdef
  have hPsum : ∀ i, P i = ∑ c ∈ C, MvPolynomial.monomial c ((P i).coeff c) := by
    intro i
    conv_lhs => rw [MvPolynomial.as_sum (P i)]
    refine Finset.sum_subset (fun c hc => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩) ?_
    intro c _ hc
    rw [MvPolynomial.notMem_support_iff.mp hc, map_zero]
  let r : Fin k → weightedReesRing κ (Fin f) D.n := fun i => ∑ c ∈ C,
    algebraMap _ (weightedReesRing κ (Fin f) D.n) (genericRankRees_ren D κ f ((P i).coeff c)) *
      ∏ j, weightedReesY κ (Fin f) D.n j ^ c j
  have hs' : ∀ i, s i = Ideal.Quotient.mk _ (r i) := by
    intro i
    rw [← hP i, hPsum i, RingHom.map_finsetSum, RingHom.map_finsetSum]
    simp only [beta_monomial]
  let ξ : D.rees ⊗[B] O := ∑ i, ∑ c ∈ C, ((∏ j, vertexY D.x D.Y D.N D.n j ^ c j) * ρ i) ⊗ₜ
    Z.ψ (genericRankRees_ren D κ f ((P i).coeff c))
  have hξ : genericRankRees_jE D O ξ =
      ∑ i, Z.toE (r i) * genericRankRees_reesMap D O (ρ i) := by
    simp only [ξ, r, map_sum, genericRankRees_jE_tmul, Finset.sum_mul, map_mul,
      map_prod, map_pow, genericRankRees_reesMap_Y, toE_algebraMap, toE_Y]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have h0 : Ideal.Quotient.mk Z.idealT (genericRankRees_jE D O ξ) = 0 := by
    rw [hξ, map_sum, ← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs' i, ← hρ i, theta_mk]
    exact (Ideal.Quotient.mk_smul_mk_quotient_map_quotient _ _).symm
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [idealT_eq, Ideal.mem_span_singleton'] at hmem
  obtain ⟨y, hy⟩ := hmem
  have hz := genericRankRees_rTensor_mkG_eq_zero ξ (y : Laurent O 1) y.2 (by
    have h1 := congrArg (fun e : genericRankRees_E D O => (e : Laurent O 1)) hy
    simp only [Subalgebra.coe_mul] at h1
    have e1 : ((genericRankRees_jE D O ξ : genericRankRees_E D O) : Laurent O 1) =
        genericRankRees_j D O ξ := rfl
    have e2 : ((tauE D O : genericRankRees_E D O) : Laurent O 1) = Laurent.tau 0 := rfl
    rw [← e1, ← h1, e2, mul_comm])
  let h : Fin k × C → D.gr := fun ic => D.grMap (MvPolynomial.monomial (ic.2 : Fin D.e →₀ ℕ) 1) * g ic.1
  let d : Fin k × C → O := fun ic => Z.ψ (genericRankRees_ren D κ f ((P ic.1).coeff ic.2))
  have hmon : ∀ (c : Fin D.e →₀ ℕ) (a : D.A), D.grMap (MvPolynomial.monomial c a) =
      D.grMapA a * D.grMap (MvPolynomial.monomial c 1) := by
    intro c a
    rw [genericRankRees_grMap_monomial, genericRankRees_grMap_monomial, map_one, one_mul]
  have hd : ∑ ic, h ic ⊗ₜ[B] d ic = 0 := by
    rw [← hz]
    simp only [ξ, map_sum, LinearMap.rTensor_tmul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort C]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [h, d, genericRankRees_mkG, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      map_mul, genericRankRees_grMap_monomial, map_one, one_mul, hρ]
  have hh : ∀ a : Fin k × C → D.A, ∑ ic, D.grMapA (a ic) * h ic = 0 → a = 0 := by
    intro a ha
    let Q : Fin k → D.polyRing := fun i => ∑ c : C, MvPolynomial.monomial (c : Fin D.e →₀ ℕ) (a (i, c))
    have hQ : ∑ i, D.grMap (Q i) * g i = 0 := by
      rw [← ha, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, RingHom.map_finsetSum, Finset.sum_mul, h]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hmon, mul_assoc]
    have hQ0 := Fintype.linearIndependent_iff.mp hg Q hQ
    funext ic
    obtain ⟨i, c⟩ := ic
    have := congrArg (MvPolynomial.coeff (c : Fin D.e →₀ ℕ)) (hQ0 i)
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply] at this
    rw [Fintype.sum_eq_single c (fun c' hc' => if_neg (fun h' => hc' (Subtype.ext h'))),
      if_pos rfl] at this
    exact this
  have hfam := genericRankRees_mem_map_of_sum_tmul h hh d hd
  have hcoeff : ∀ (c : Fin D.e →₀ ℕ) (hc : c ∈ C), (P i0).coeff c = 0 := fun c hc =>
    Z.eq_zero_of_mem _ (hfam (i0, ⟨c, hc⟩))
  rw [← hP i0, hPsum i0, Finset.sum_eq_zero fun c hc => by rw [hcoeff c hc, map_zero], map_zero]

end FiniteProjection

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

theorem theta_smul (a : D.polyRing) (γ : D.gr) :
    letI := Z.algebraM
    Z.theta (D.grMap a * γ) =
      algebraMap (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) (Z.omega a) *
        Z.theta γ := by
  let _ := Z.algebraE
  let _ := Z.algebraM
  rw [Z.theta.map_mul, ← Z.algebraMap_omega]

theorem mk_mem_span_theta (y : genericRankRees_E D O) :
    letI := Z.algebraM
    letI : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
    Ideal.Quotient.mk Z.idealT y ∈
      Submodule.span (genericRankRees_S D κ f) (Set.range Z.theta) := by
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
  have hy := Z.mem_span_xpow y
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    refine Submodule.subset_span ⟨Ideal.Quotient.mk _ (∏ i, vertexX D.x D.Y D.N D.n i ^ β i), ?_⟩
    rw [theta_mk, map_prod]
    simp only [map_pow, genericRankRees_reesMap_X]
    rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [RingHom.map_add]; exact add_mem ha hb
  | smul r x _ hx =>
    rw [Z.smul_eq]
    change Ideal.Quotient.mk _ (algebraMap (weightedReesRing κ (Fin f) D.n) _ r * x) ∈ _
    rw [← Ideal.Quotient.mk_smul_mk_quotient_map_quotient]
    exact Submodule.smul_mem _ _ hx

theorem moduleFinite_quot :
    letI := Z.algebraM
    letI : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
    Module.Finite (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := by
  classical
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
  have := Z.moduleFinite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := weightedReesRing κ (Fin f) D.n)
    (M := genericRankRees_E D O)
  refine ⟨⟨s.image (Ideal.Quotient.mk Z.idealT), ?_⟩⟩
  rw [eq_top_iff]
  rintro m -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
  have hy : y ∈ Submodule.span (weightedReesRing κ (Fin f) D.n) (s : Set _) := hs ▸ Submodule.mem_top
  rw [Finset.coe_image]
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [RingHom.map_add]; exact add_mem ha hb
  | smul r x _ hx =>
    rw [Z.smul_eq]
    change Ideal.Quotient.mk _ (algebraMap (weightedReesRing κ (Fin f) D.n) _ r * x) ∈ _
    rw [← Ideal.Quotient.mk_smul_mk_quotient_map_quotient]
    exact Submodule.smul_mem _ _ hx

theorem rank_quot [Module.Flat B O] [D.P.IsPrime] :
    letI := Z.algebraM
    letI : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
    genericRank (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) = D.rank := by
  classical
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
  let _ : Module D.polyRing D.gr := D.grAlgebra.toModule
  have := weightedReesT_span_isPrime (κ := κ) (υ := Fin f) D.n_pos
  have hdom : IsDomain (genericRankRees_S D κ f) := Ideal.Quotient.isDomain _
  have : Nontrivial (genericRankRees_S D κ f) := hdom.toNontrivial
  have : StrongRankCondition (genericRankRees_S D κ f) := commRing_strongRankCondition _
  have := Z.moduleFinite_quot
  obtain ⟨g, hg, htg⟩ := genericRankFamily_exists_of_bound (R := D.polyRing)
    (M := D.gr) (Module.finrank (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT))
    (fun s hs => by
      have h1 := Z.theta_linearIndependent _ (hs.comp _ (Fintype.equivFin s).symm.injective)
      have h2 := h1.fintype_card_le_finrank
      rw [Fintype.card_fin, Fintype.card_coe] at h2
      exact h2)
  have hspan : ∀ x ∈ Submodule.span D.polyRing (Set.range g),
      Z.theta x ∈ Submodule.span (genericRankRees_S D κ f) (Set.range fun i => Z.theta (g i)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [Z.theta.map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Z.theta.map_add]; exact add_mem ha hb
    | smul a x _ hx =>
      change Z.theta (D.grMap a * x) ∈ _
      rw [Z.theta_smul, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  have h := genericRankFamily_eq_card (Z.theta_linearIndependent g hg) (fun m => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
    refine genericRankFamily_torsion_mem_of_mem_span ?_ (Z.mk_mem_span_theta y)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨a, ha, haγ⟩ := htg γ
    refine ⟨Z.omega a, fun h0 => ha (Z.omega_injective (h0.trans (map_zero _).symm)), ?_⟩
    rw [Algebra.smul_def, ← Z.theta_smul]
    exact hspan _ haγ)
  rw [h, Fintype.card_fin]
  rfl

end FiniteProjection

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

theorem alpha_unique (α' : D.A →+* MvPowerSeries (Fin f) κ)
    (h : ∀ b : B, Z.ψ (genericRankRees_ren D κ f (α' (Ideal.Quotient.mk D.P b))) -
      algebraMap B O b ∈ D.P.map (algebraMap B O)) : α' = Z.alpha := by
  refine RingHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : Z.kappaEquiv (α' (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk _ (algebraMap B O b) := Ideal.Quotient.eq.mpr (h b)
  have h2 : Z.kappaEquiv (Z.alpha (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk _ (algebraMap B O b) := Ideal.Quotient.eq.mpr (Z.alpha_spec b)
  exact Z.kappaEquiv.injective (h1.trans h2.symm)

theorem omega_eq (ω' : D.polyRing →+* genericRankRees_S D κ f)
    (hC : ∀ a, ω' (MvPolynomial.C a) = Ideal.Quotient.mk _ (algebraMap _
      (weightedReesRing κ (Fin f) D.n) (genericRankRees_ren D κ f (Z.alpha a))))
    (hX : ∀ j, ω' (MvPolynomial.X j) = Ideal.Quotient.mk _ (weightedReesY κ (Fin f) D.n j)) :
    ω' = Z.omega := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [hC, omega, RingHom.comp_apply, MvPolynomial.map_C, beta_C]
  · intro j
    rw [hX, omega, RingHom.comp_apply, MvPolynomial.map_X, beta_X]

theorem rank_eq_rank [Module.Flat B O] [D.P.IsPrime] :
    letI := Z.ψ.toAlgebra
    genericRank (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O = D.rank := by
  let _ := Z.algebraE
  have := genericRankRees_isDomain_R (D := D) (κ := κ) (f := f)
  have : IsNoetherianRing (weightedReesRing κ (Fin f) D.n) :=
    weightedReesRing_isNoetherianRing (κ := κ) (υ := Fin f) (e := D.n)
  have := weightedReesT_span_isPrime (κ := κ) (υ := Fin f) D.n_pos
  have := Z.moduleFinite
  rw [Z.rank_eq, ← genericRank_quotient_span_singleton genericRankRees_T_ne_zero
    (fun e he => Z.tau_smul_eq_zero e he)]
  exact Z.rank_quot

end FiniteProjection

end GenericData

end Descent

end LargeCharacteristic

end
