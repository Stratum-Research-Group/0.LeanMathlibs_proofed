import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.ChartEmbedding
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank

open Polynomial

section

variable {A : Type u} [CommRing A]

def gradedPrimeIdeal (𝔡 P : Ideal A) : Ideal (reesAlgebra 𝔡) where
  carrier := {f | ∀ i, (f : A[X]).coeff i ∈ P * 𝔡 ^ i}
  add_mem' {f g} hf hg i := by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add, coeff_add] at *
    exact Ideal.add_mem _ (hf i) (hg i)
  zero_mem' i := by simp
  smul_mem' c f hf i := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨j, l⟩ e
    have e' : j + l = i := by simpa using e
    rw [← e']
    have h1 := (mem_reesAlgebra_iff 𝔡 _).1 c.2 j
    have h2 := hf l
    have : (𝔡 ^ j) * (P * 𝔡 ^ l) = P * 𝔡 ^ (j + l) := by rw [pow_add]; ring
    rw [← this]
    exact Ideal.mul_mem_mul h1 h2

private lemma f_powmem_sup_pow {A : Type u} [CommRing A] {P D I J : Ideal A} (hI : I ≤ D) (hJ : J ≤ D)
    {L K : ℕ} (hIL : I ^ L ≤ P * D ^ L) (hJK : J ^ K ≤ P * D ^ K) :
    (I ⊔ J) ^ (L + K) ≤ P * D ^ (L + K) := by
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  have hi' : i ≤ L + K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine Ideal.mul_le_left.trans ?_
  by_cases hn : L ≤ i
  · have e : P * D ^ (L + K) = (P * D ^ L) * D ^ (i - L) * D ^ (L + K - i) := by
      have h : L + K = L + (i - L) + (L + K - i) := by omega
      conv_lhs => rw [h, pow_add, pow_add]
      ring
    rw [e, show I ^ i = I ^ L * I ^ (i - L) by rw [← pow_add]; congr 1; omega]
    exact Ideal.mul_mono (Ideal.mul_mono hIL (Ideal.pow_right_mono hI _)) (Ideal.pow_right_mono hJ _)
  · have e : P * D ^ (L + K) = D ^ i * ((P * D ^ K) * D ^ (L + K - i - K)) := by
      have h : L + K = i + K + (L + K - i - K) := by omega
      conv_lhs => rw [h, pow_add, pow_add]
      ring
    rw [e, show J ^ (L + K - i) = J ^ K * J ^ (L + K - i - K) by rw [← pow_add]; congr 1; omega]
    exact Ideal.mul_mono (Ideal.pow_right_mono hI _) (Ideal.mul_mono hJK (Ideal.pow_right_mono hJ _))

lemma exists_pow_not_mem_mul_pow [IsNoetherianRing A] (𝔡 P : Ideal A) [hP : P.IsPrime] (S : Set A) (hSf : S.Finite)
    (hS : Ideal.span S = 𝔡) (x₀ : A) (hx₀ : x₀ ∈ 𝔡) (hnzd : x₀ ∈ nonZeroDivisors A) :
    ∃ d ∈ S, ∀ L, 1 ≤ L → d ^ L ∉ P * 𝔡 ^ L := by
  classical
  by_contra hcon
  push_neg at hcon
  have key : ∀ s : Finset A, (↑s ⊆ S) → ∃ K, 1 ≤ K ∧ Ideal.span (s : Set A) ^ K ≤ P * 𝔡 ^ K := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1, le_rfl, by simp⟩
    | @insert d s hds ih =>
      intro hsub
      have hdS : d ∈ S := hsub (by simp)
      obtain ⟨K, hK1, hK⟩ := ih (fun x hx => hsub (by simp [hx]))
      obtain ⟨L, hL1, hL⟩ := hcon d hdS
      refine ⟨L + K, by omega, ?_⟩
      rw [Finset.coe_insert, Ideal.span_insert]
      apply f_powmem_sup_pow
      · rw [Ideal.span_singleton_le_iff_mem, ← hS]; exact Ideal.subset_span hdS
      · rw [← hS]; exact Ideal.span_mono (fun x hx => hsub (by simp [hx]))
      · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact hL
      · exact hK
  obtain ⟨K, -, hK⟩ := key hSf.toFinset (by simp)
  rw [Set.Finite.coe_toFinset, hS] at hK
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P (𝔡 ^ K)
    (IsNoetherian.noetherian _) (by rwa [Ideal.smul_eq_mul])
  have h0 : r * x₀ ^ K = 0 := hr _ (Ideal.pow_mem_pow hx₀ K)
  have hr0 : r = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hnzd K)).1 h0
  rw [hr0, zero_sub] at hr1
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hr1 isUnit_one.neg)

end

section

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma coeff_mem_piece (Q : BigradedData A K) (s : Q.bigradedAlgebra) (ν : ℕ × ℕ) :
    (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν ∈ Q.piece ν := by
  classical
  obtain ⟨s, hs⟩ := s
  change s.coeff ν ∈ Q.piece ν
  induction hs using Algebra.adjoin_induction generalizing ν with
  | mem x hx =>
    obtain ⟨μ, y, hy, rfl⟩ := hx
    rw [bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h]; exact Submodule.smul_mem _ a Q.one_mem_piece
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx ν) (hy ν)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Submodule.sum_mem _ fun m₁ _ => ?_
    rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun m₂ _ => ?_
    split_ifs with h
    · rw [← h]; exact Q.mul_mem_piece _ _ _ _ (hx m₁) (hy m₂)
    · exact zero_mem _

end

section

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees KaehlerDifferential TensorProduct

lemma exists_basis_of_etale {k L : Type u} [Field k] [CommRing L] [Algebra k L] (n : ℕ) (z : Fin n → L)
    (h : @Algebra.Etale (MvPolynomial (Fin n) k) L _ _ (MvPolynomial.aeval z).toRingHom.toAlgebra) :
    ∃ B : Module.Basis (Fin n) L (Ω[L⁄k]), ∀ i, B i = KaehlerDifferential.D k L (z i) := by
  letI : Algebra (MvPolynomial (Fin n) k) L := (MvPolynomial.aeval z).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin n) k) L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
    simp
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) k) L := inferInstance
  refine ⟨(Algebra.TensorProduct.basis L (KaehlerDifferential.mvPolynomialBasis k (Fin n))).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) L), fun i => ?_⟩
  have hb : KaehlerDifferential.mvPolynomialBasis k (Fin n) i =
      KaehlerDifferential.D k (MvPolynomial (Fin n) k) (MvPolynomial.X i) :=
    Module.Basis.apply_eq_iff.2 (KaehlerDifferential.mvPolynomialBasis_repr_D_X _ _ _)
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hb,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D, RingHom.algebraMap_toAlgebra]
  simp

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {C : Type u} [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra k[X] C]
  [IsScalarTower k k[X] C] [SMulCommClass k[X] A C]

lemma kaehlerD_parameter_mul_mem {T : C} (hT : algebraMap k[X] C X = T) (N' : Submodule C Ω[C⁄k[X]])
    (hN' : Ideal.span {T} • (⊤ : Submodule C Ω[C⁄k[X]]) ≤ N') (y : C) :
    KaehlerDifferential.D k[X] C (T * y) ∈ N' := by
  have hD : KaehlerDifferential.D k[X] C T = 0 := by
    rw [← hT]; exact (KaehlerDifferential.D k[X] C).map_algebraMap X
  rw [Derivation.leibniz, hD, smul_zero, add_zero]
  exact hN' (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self T) Submodule.mem_top)

lemma kaehlerD_mem_of_mem_span {T : C} (hT : algebraMap k[X] C X = T) (N' : Submodule C Ω[C⁄k[X]])
    (hN' : Ideal.span {T} • (⊤ : Submodule C Ω[C⁄k[X]]) ≤ N') {y : C} (hy : y ∈ Ideal.span {T}) :
    KaehlerDifferential.D k[X] C y ∈ N' := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [mul_comm]
  exact kaehlerD_parameter_mul_mem hT N' hN' c

lemma kaehlerD_algebraMap_mem (IS : Ideal A) {d : ℕ} (t : Fin d → A)
    (hEt : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) :
      MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.Etale)
    {T : C} (hT : algebraMap k[X] C X = T) (hIS : ∀ a ∈ IS, algebraMap A C a ∈ Ideal.span {T})
    (N' : Submodule C Ω[C⁄k[X]]) (hN' : Ideal.span {T} • (⊤ : Submodule C Ω[C⁄k[X]]) ≤ N')
    (ht : ∀ i, KaehlerDifferential.D k[X] C (algebraMap A C (t i)) ∈ N') (a : A) :
    KaehlerDifferential.D k[X] C (algebraMap A C a) ∈ N' := by
  classical
  set M := Ω[C⁄k[X]] ⧸ N' with hMdef
  have hTors : Module.IsTorsionBySet A M (IS : Set A) := by
    intro m b
    induction m using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← algebraMap_smul C (b : A) x]
      exact hN' (Submodule.smul_mem_smul (hIS b b.2) Submodule.mem_top)
  letI : Module (A ⧸ IS) M := hTors.module
  letI : Algebra (MvPolynomial (Fin d) k) (A ⧸ IS) :=
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) :
      MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) (A ⧸ IS) := hEt
  letI : Module (MvPolynomial (Fin d) k) M :=
    Module.compHom M (algebraMap (MvPolynomial (Fin d) k) (A ⧸ IS))
  haveI : IsScalarTower (MvPolynomial (Fin d) k) (A ⧸ IS) M :=
    ⟨fun r b m => by
      show (r • b) • m = (algebraMap (MvPolynomial (Fin d) k) (A ⧸ IS) r) • (b • m)
      rw [Algebra.smul_def, mul_smul]⟩
  let δ₀ : A → M := fun a => Submodule.Quotient.mk (KaehlerDifferential.D k[X] C (algebraMap A C a))
  have δ₀_add : ∀ x y, δ₀ (x + y) = δ₀ x + δ₀ y := by
    intro x y
    simp only [δ₀, map_add, Submodule.Quotient.mk_add]
  have δ₀_mul : ∀ x y, δ₀ (x * y) = x • δ₀ y + y • δ₀ x := by
    intro x y
    simp only [δ₀, map_mul, Derivation.leibniz, Submodule.Quotient.mk_add]
    rw [← algebraMap_smul C x, ← algebraMap_smul C y, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul]
  have δ₀_IS : ∀ x ∈ IS, δ₀ x = 0 := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (kaehlerD_mem_of_mem_span hT N' hN' (hIS x hx))
  let out : A ⧸ IS → A := Function.surjInv Ideal.Quotient.mk_surjective
  let δ : A ⧸ IS → M := fun b => δ₀ (out b)
  have δ_mk : ∀ x, δ (Ideal.Quotient.mk IS x) = δ₀ x := by
    intro x
    have h : out (Ideal.Quotient.mk IS x) - x ∈ IS :=
      Ideal.Quotient.eq.mp (Function.surjInv_eq Ideal.Quotient.mk_surjective _)
    have h2 : δ₀ (out (Ideal.Quotient.mk IS x)) = δ₀ x + δ₀ (out (Ideal.Quotient.mk IS x) - x) := by
      rw [← δ₀_add, add_sub_cancel]
    show δ₀ (out (Ideal.Quotient.mk IS x)) = δ₀ x
    rw [h2, δ₀_IS _ h, add_zero]
  have δ_add : ∀ x y, δ (x + y) = δ x + δ y := by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, δ_mk, δ_mk, δ_mk, δ₀_add]
  have δ_mul : ∀ x y, δ (x * y) = x • δ y + y • δ x := by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, δ_mk, δ_mk, δ_mk, δ₀_mul]
    rfl
  have δ_alg : ∀ r : MvPolynomial (Fin d) k, δ (algebraMap (MvPolynomial (Fin d) k) (A ⧸ IS) r) = 0 := by
    intro r
    show δ (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) r) = 0
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, ← Ideal.Quotient.mk_algebraMap, δ_mk]
      show Submodule.Quotient.mk (KaehlerDifferential.D k[X] C (algebraMap A C (algebraMap k A c))) = 0
      rw [← IsScalarTower.algebraMap_apply k A C, IsScalarTower.algebraMap_apply k k[X] C,
        Derivation.map_algebraMap, Submodule.Quotient.mk_zero]
    | add p q hp hq => rw [map_add, δ_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, δ_mul, hp, MvPolynomial.aeval_X, δ_mk, smul_zero, add_zero,
        show δ₀ (t i) = 0 from (Submodule.Quotient.mk_eq_zero _).2 (ht i), smul_zero]
  let δ' : Derivation (MvPolynomial (Fin d) k) (A ⧸ IS) M :=
    { toFun := δ
      map_add' := δ_add
      map_smul' := by
        intro r x
        rw [RingHom.id_apply, Algebra.smul_def, δ_mul, δ_alg, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        show δ 1 = 0
        rw [← map_one (Ideal.Quotient.mk IS), δ_mk]
        show Submodule.Quotient.mk (KaehlerDifferential.D k[X] C (algebraMap A C 1)) = 0
        rw [map_one, Derivation.map_one_eq_zero, Submodule.Quotient.mk_zero]
      leibniz' := δ_mul }
  have hzero : δ' (Ideal.Quotient.mk IS a) = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D δ',
      Subsingleton.elim (KaehlerDifferential.D (MvPolynomial (Fin d) k) (A ⧸ IS) (Ideal.Quotient.mk IS a)) 0,
      map_zero]
  have h2 : δ₀ a = 0 := (δ_mk a).symm.trans hzero
  exact (Submodule.Quotient.mk_eq_zero _).1 h2

end

section

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees KaehlerDifferential

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {C : Type u} [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra k[X] C]
  [IsScalarTower k k[X] C] [SMulCommClass k[X] A C]

lemma kaehlerD_mem_of_generators (Q : BigradedData A K) {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)}
    {w : Fin J.rank → K} (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) (hm : m ≠ 0)
    (ι : Q.bigradedAlgebra →+* C) (hι : ∀ a, ι (algebraMap A Q.bigradedAlgebra a) = algebraMap A C a)
    {T : C} (hT : algebraMap k[X] C X = T) (hIS : ∀ a ∈ Q.baseIdeal, algebraMap A C a ∈ Ideal.span {T})
    (N' : Submodule C Ω[C⁄k[X]]) (hN' : Ideal.span {T} • (⊤ : Submodule C Ω[C⁄k[X]]) ≤ N')
    (hw : ∀ l, KaehlerDifferential.D k[X] C (ι (Q.generator (hJ.1 l))) ∈ N')
    (hA : ∀ a, KaehlerDifferential.D k[X] C (algebraMap A C a) ∈ N')
    (u : Q.bigradedAlgebra) (hu : IsUnit (ι u)) (hsurj : ∀ z : C, ∃ (s : Q.bigradedAlgebra) (j : ℕ), z * ι u ^ j = ι s) (z : C) :
    KaehlerDifferential.D k[X] C z ∈ N' := by
  have hsmulT : ∀ c ∈ Ideal.span {T}, ∀ ω : Ω[C⁄k[X]], c • ω ∈ N' := fun c hc ω =>
    hN' (Submodule.smul_mem_smul hc Submodule.mem_top)
  have hgen_add : ∀ (ν : ℕ × ℕ) (x y : K) (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν),
      Q.generator (add_mem hx hy) = Q.generator hx + Q.generator hy := by
    intro ν x y hx hy
    apply Subtype.ext
    simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_add]
  have hgen_smul : ∀ (ν : ℕ × ℕ) (a : A) (x : K) (hx : x ∈ Q.piece ν),
      Q.generator (Submodule.smul_mem _ a hx) = a • Q.generator hx := by
    intro ν a x hx
    apply Subtype.ext
    simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.smul_single]
  have hgen_zero : ∀ ν : ℕ × ℕ, Q.generator (zero_mem (Q.piece ν)) = 0 := by
    intro ν
    apply Subtype.ext
    simp [BigradedData.generator, bigradedMonomial]
  have hgen_congr : ∀ (μ ν : ℕ × ℕ) (h : μ = ν) (x : K) (hx : x ∈ Q.piece μ) (hx' : x ∈ Q.piece ν),
      Q.generator hx = Q.generator hx' := by
    intro μ ν h x hx hx'
    subst h
    rfl
  have hι_smul : ∀ (a : A) (g : Q.bigradedAlgebra), ι (a • g) = algebraMap A C a * ι g := by
    intro a g
    rw [Algebra.smul_def, map_mul, hι]
  have hD_smul : ∀ (a : A) (g : Q.bigradedAlgebra), KaehlerDifferential.D k[X] C (ι g) ∈ N' →
      KaehlerDifferential.D k[X] C (ι (a • g)) ∈ N' := by
    intro a g hg
    rw [hι_smul, Derivation.leibniz]
    exact N'.add_mem (N'.smul_mem _ hg) (N'.smul_mem _ (hA a))
  have hD_smul' : ∀ a ∈ Q.baseIdeal, ∀ g : Q.bigradedAlgebra,
      KaehlerDifferential.D k[X] C (ι (a • g)) ∈ N' := by
    intro a ha g
    rw [hι_smul, Derivation.leibniz]
    exact N'.add_mem (hsmulT _ (hIS a ha) _) (N'.smul_mem _ (hA a))
  have hG : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ J.degreeBound → ∀ (x : K) (hx : x ∈ Q.piece ν),
      KaehlerDifferential.D k[X] C (ι (Q.generator hx)) ∈ N' := by
    intro ν hν x hx
    obtain ⟨c, hc, -⟩ := hJ.2.1 ν hν x hx
    let p : K → Prop := fun y => ∃ hy : y ∈ Q.piece ν, KaehlerDifferential.D k[X] C (ι (Q.generator hy)) ∈ N'
    have hp_add : ∀ y y', p y → p y' → p (y + y') := by
      rintro y y' ⟨hy, hy'⟩ ⟨hz, hz'⟩
      refine ⟨add_mem hy hz, ?_⟩
      rw [hgen_add ν y y' hy hz, map_add, map_add]
      exact N'.add_mem hy' hz'
    have hsum : ∀ f : {i // J.degree i = ν} → A, p (∑ i, f i • w i.1) := by
      intro f
      apply Finset.sum_induction _ p hp_add
      · refine ⟨zero_mem _, ?_⟩
        rw [hgen_zero, map_zero, map_zero]
        exact N'.zero_mem
      · intro i _
        have hwi : w i.1 ∈ Q.piece ν := by
          have := hJ.1 i.1
          rwa [i.2] at this
        refine ⟨Submodule.smul_mem _ _ hwi, ?_⟩
        rw [hgen_smul ν _ _ hwi]
        apply hD_smul
        rw [hgen_congr ν (J.degree i.1) i.2.symm _ hwi (hJ.1 i.1)]
        exact hw i.1
    have hrest : ∀ y ∈ Q.baseIdeal ^ m • Q.piece ν, p y := by
      intro y hy
      refine Submodule.smul_induction_on (p := p) hy (fun r hr n hn => ?_) hp_add
      refine ⟨Submodule.smul_mem _ r hn, ?_⟩
      rw [hgen_smul ν r n hn]
      exact hD_smul' r (Ideal.pow_le_self hm hr) _
    have hx' := hp_add _ _ (hrest _ hc) (hsum fun i => quotientLift _ (κ (c i)))
    simp only [sub_add_cancel] at hx'
    obtain ⟨_, h⟩ := hx'
    exact h
  have key : ∀ s : Q.bigradedAlgebra, KaehlerDifferential.D k[X] C (ι s) ∈ N' := by
    rintro ⟨s, hs⟩
    have hs' : s ∈ Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧
        ν.1 + ν.2 ≤ J.degreeBound ∧ f = bigradedMonomial ν x} := by
      rw [hpres.1]; exact hs
    revert hs
    induction hs' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ν, x, hx, hν, rfl⟩ := hx
      intro hs
      exact hG ν hν x hx
    | algebraMap a =>
      intro hs
      have : (⟨algebraMap A _ a, hs⟩ : Q.bigradedAlgebra) = algebraMap A Q.bigradedAlgebra a := rfl
      rw [this, hι]
      exact hA a
    | add x y hx hy ihx ihy =>
      intro hs
      have hx' : x ∈ Q.bigradedAlgebra := hpres.1 ▸ hx
      have hy' : y ∈ Q.bigradedAlgebra := hpres.1 ▸ hy
      have : (⟨x + y, hs⟩ : Q.bigradedAlgebra) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [this, map_add, map_add]
      exact N'.add_mem (ihx hx') (ihy hy')
    | mul x y hx hy ihx ihy =>
      intro hs
      have hx' : x ∈ Q.bigradedAlgebra := hpres.1 ▸ hx
      have hy' : y ∈ Q.bigradedAlgebra := hpres.1 ▸ hy
      have : (⟨x * y, hs⟩ : Q.bigradedAlgebra) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [this, map_mul, Derivation.leibniz]
      exact N'.add_mem (N'.smul_mem _ (ihy hy')) (N'.smul_mem _ (ihx hx'))
  obtain ⟨s, j, hs⟩ := hsurj z
  have h1 : KaehlerDifferential.D k[X] C (z * ι u ^ j) ∈ N' := by
    rw [hs]; exact key s
  have h2 : KaehlerDifferential.D k[X] C (ι u ^ j) ∈ N' := by
    rw [← map_pow]; exact key _
  rw [Derivation.leibniz] at h1
  have h3 : ι u ^ j • KaehlerDifferential.D k[X] C z ∈ N' := by
    have := N'.sub_mem h1 (N'.smul_mem z h2)
    simpa using this
  obtain ⟨v, hv⟩ := hu.pow j
  have h4 : KaehlerDifferential.D k[X] C z = (↑v⁻¹ : C) • (ι u ^ j • KaehlerDifferential.D k[X] C z) := by
    rw [← hv, smul_smul, Units.inv_mul, one_smul]
  rw [h4]
  exact N'.smul_mem _ h3

end

section

open KaehlerDifferential TensorProduct

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [Algebra k[X] C]

lemma exists_fibre_rank_le {T : C} (hT : algebraMap k[X] C X = T) (hTnzd : T ∈ nonZeroDivisors C) (hTnu : ¬ IsUnit T)
    [Module.Finite C Ω[C⁄k[X]]] {ι : Type*} [Fintype ι] (g : ι → C)
    (hgen : (⊤ : Submodule C Ω[C⁄k[X]]) ≤
      Submodule.span C (Set.range fun i => KaehlerDifferential.D k[X] C (g i)) ⊔
        Ideal.span {T} • (⊤ : Submodule C Ω[C⁄k[X]])) :
    ∃ P : PrimeSpectrum (Localization.Away T), Module.finrank P.asIdeal.ResidueField
      (TensorProduct (Localization.Away T) P.asIdeal.ResidueField
        (KaehlerDifferential k[X] (Localization.Away T))) ≤ Fintype.card ι := by
  classical
  obtain ⟨r, hr1, hrle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := Ideal.span {T}) (N := Submodule.span C (Set.range fun i => KaehlerDifferential.D k[X] C (g i)))
    (N' := ⊤) (P := ⊤) Module.Finite.fg_top le_rfl hgen
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hr1
  have hnil : ¬ IsNilpotent (T * r) := by
    rintro ⟨n, hn⟩
    rw [mul_pow] at hn
    have hrn : r ^ n = 0 := (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hTnzd n)).1 hn
    have hu : IsUnit (1 - r) := IsNilpotent.isUnit_one_sub ⟨n, hrn⟩
    have : 1 - r = (-y) * T := by rw [neg_mul, hy]; ring
    rw [this] at hu
    exact hTnu (isUnit_of_mul_isUnit_right hu)
  obtain ⟨p, hp, hTr⟩ : ∃ p : Ideal C, p.IsPrime ∧ T * r ∉ p := by
    by_contra h
    push Not at h
    exact hnil (nilpotent_iff_mem_prime.2 h)
  have hTp : T ∉ p := fun h => hTr (p.mul_mem_right r h)
  have hrp : r ∉ p := fun h => hTr (p.mul_mem_left T h)
  have hdisj : Disjoint (Submonoid.powers T : Set C) (p : Set C) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hTp (hp.mem_of_pow_mem n hx)
  obtain ⟨P, hPdef⟩ : ∃ P : PrimeSpectrum (Localization.Away T), P.asIdeal = Ideal.map (algebraMap C (Localization.Away T)) p :=
    ⟨⟨Ideal.map (algebraMap C (Localization.Away T)) p,
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers T) (Localization.Away T) p hp hdisj⟩, rfl⟩
  have hrP : algebraMap C (Localization.Away T) r ∉ P.asIdeal := by
    intro h
    rw [hPdef] at h
    apply hrp
    have hu := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers T) (Localization.Away T) hp hdisj
    rw [← hu]
    exact h
  
  let SL : Submodule (Localization.Away T) Ω[(Localization.Away T)⁄k[X]] :=
    Submodule.span (Localization.Away T) (Set.range fun i => KaehlerDifferential.D k[X] (Localization.Away T) (algebraMap C (Localization.Away T) (g i)))
  have hC : ∀ a : C, algebraMap C (Localization.Away T) r • KaehlerDifferential.D k[X] (Localization.Away T) (algebraMap C (Localization.Away T) a) ∈ SL := by
    intro a
    have h0 : r • KaehlerDifferential.D k[X] C a ∈
        Submodule.span C (Set.range fun i => KaehlerDifferential.D k[X] C (g i)) :=
      hrle (Submodule.smul_mem_pointwise_smul _ r ⊤ trivial)
    have h1 := Submodule.mem_map_of_mem (f := KaehlerDifferential.map k[X] k[X] C (Localization.Away T)) h0
    rw [Submodule.map_span, map_smul, KaehlerDifferential.map_D, ← Set.range_comp] at h1
    have h2 : (⇑(KaehlerDifferential.map k[X] k[X] C (Localization.Away T)) ∘ fun i => KaehlerDifferential.D k[X] C (g i)) =
        fun i => KaehlerDifferential.D k[X] (Localization.Away T) (algebraMap C (Localization.Away T) (g i)) := by
      funext i
      simp
    rw [h2] at h1
    rw [algebraMap_smul]
    exact Submodule.span_le_restrictScalars C (Localization.Away T) _ h1
  have hL : ∀ ω : Ω[(Localization.Away T)⁄k[X]], algebraMap C (Localization.Away T) r • ω ∈ SL := by
    intro ω
    have hω : ω ∈ Submodule.span (Localization.Away T) (Set.range (KaehlerDifferential.D k[X] (Localization.Away T))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ℓ, rfl⟩ := hx
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := (Localization.Away T)) (Submonoid.powers T) ℓ
      dsimp only
      obtain ⟨n, hn⟩ := s.2
      have hspec := IsLocalization.mk'_spec (Localization.Away T) a s
      have hs : (s : C) = T ^ n := hn.symm
      have hsX : algebraMap C (Localization.Away T) (s : C) = algebraMap k[X] (Localization.Away T) (X ^ n) := by
        rw [hs, IsScalarTower.algebraMap_apply k[X] C (Localization.Away T), map_pow (algebraMap k[X] C), hT]
      have hDt : KaehlerDifferential.D k[X] (Localization.Away T) (algebraMap C (Localization.Away T) (s : C)) = 0 := by
        rw [hsX]
        exact (KaehlerDifferential.D k[X] (Localization.Away T)).map_algebraMap _
      have hlei := (KaehlerDifferential.D k[X] (Localization.Away T)).leibniz (IsLocalization.mk' (Localization.Away T) a s) (algebraMap C (Localization.Away T) s)
      rw [hspec, hDt, smul_zero, zero_add] at hlei
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away T) s
      have : KaehlerDifferential.D k[X] (Localization.Away T) (IsLocalization.mk' (Localization.Away T) a s) =
          (↑u⁻¹ : (Localization.Away T)) • KaehlerDifferential.D k[X] (Localization.Away T) (algebraMap C (Localization.Away T) a) := by
        rw [hlei, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this, smul_comm]
      exact SL.smul_mem _ (hC a)
    | zero => simp
    | add x z _ _ hx hz => rw [smul_add]; exact SL.add_mem hx hz
    | smul c x _ hx => rw [smul_comm]; exact SL.smul_mem c hx
  
  refine ⟨P, ?_⟩
  set ρ : P.asIdeal.ResidueField := algebraMap (Localization.Away T) P.asIdeal.ResidueField (algebraMap C (Localization.Away T) r) with hρdef
  have hρ : ρ ≠ 0 := by
    rw [hρdef, Ne, Ideal.algebraMap_residueField_eq_zero]
    exact hrP
  let v : ι → TensorProduct (Localization.Away T) P.asIdeal.ResidueField Ω[(Localization.Away T)⁄k[X]] := fun i =>
    (1 : P.asIdeal.ResidueField) ⊗ₜ[(Localization.Away T)] KaehlerDifferential.D k[X] (Localization.Away T) (algebraMap C (Localization.Away T) (g i))
  have h1 : ∀ ν ∈ SL, (1 : P.asIdeal.ResidueField) ⊗ₜ[(Localization.Away T)] ν ∈ Submodule.span P.asIdeal.ResidueField (Set.range v) := by
    intro ν hν
    induction hν using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx =>
      have e : (1 : P.asIdeal.ResidueField) ⊗ₜ[(Localization.Away T)] (c • x) = (algebraMap (Localization.Away T) P.asIdeal.ResidueField c) • ((1 : P.asIdeal.ResidueField) ⊗ₜ[(Localization.Away T)] x) := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ hx
  have htop : Submodule.span P.asIdeal.ResidueField (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul x ω =>
      have hx : x = (x * ρ⁻¹) * ρ := by rw [mul_assoc, inv_mul_cancel₀ hρ, mul_one]
      have e : x ⊗ₜ[(Localization.Away T)] ω =
          (x * ρ⁻¹) • ((1 : P.asIdeal.ResidueField) ⊗ₜ[(Localization.Away T)] (algebraMap C (Localization.Away T) r • ω)) := by
        calc x ⊗ₜ[(Localization.Away T)] ω = ((x * ρ⁻¹) * ρ) ⊗ₜ[(Localization.Away T)] ω := by rw [← hx]
          _ = (x * ρ⁻¹) • (ρ ⊗ₜ[(Localization.Away T)] ω) := by rw [TensorProduct.smul_tmul', smul_eq_mul]
          _ = (x * ρ⁻¹) • ((algebraMap C (Localization.Away T) r • (1 : P.asIdeal.ResidueField)) ⊗ₜ[(Localization.Away T)] ω) := by
            rw [hρdef, Algebra.algebraMap_eq_smul_one]
          _ = (x * ρ⁻¹) • ((1 : P.asIdeal.ResidueField) ⊗ₜ[(Localization.Away T)] (algebraMap C (Localization.Away T) r • ω)) := by
            rw [TensorProduct.smul_tmul]
      rw [e]
      exact Submodule.smul_mem _ _ (h1 _ (hL ω))
    | add x z hx hz => exact Submodule.add_mem _ (hx trivial) (hz trivial)
  have hfin := finrank_range_le_card (R := P.asIdeal.ResidueField) v
  unfold Set.finrank at hfin
  rw [htop, finrank_top] at hfin
  exact hfin

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank
