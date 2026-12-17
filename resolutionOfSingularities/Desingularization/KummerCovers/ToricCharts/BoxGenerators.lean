import Desingularization.KummerCovers.ToricCharts.AdmissibleElements

open TensorProduct

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

variable {O : Type u} [CommRing O] {O' : Type u} [CommRing O'] [Algebra O O'] {A : Type u} [CommRing A] [Algebra O A]
  {ϖ : O} {ϖ' : O'} {m r s d : ℕ} {a' : Fin r → ℕ} {u : Aˣ} {x : Fin r → A} {y : Fin s → A}
  {v : Fin r → (KummerCover d u)ˣ} {Mi : Fin r → ℕ} {M : ℕ} {c : Fin r → ℤ}
  (H : BezoutChartData ϖ ϖ' m a' u x y v Mi M c)

noncomputable instance instAlgebraTensorProductCs : Algebra (A ⊗[O] O') (Cs H) := (α H).toAlgebra

theorem smul_eq_baseMap_mul (a : A ⊗[O] O') (z : Cs H) : a • z = α H a * z := Algebra.smul_def _ _

open scoped Classical in

noncomputable def gen (p : (Fin (latticeRank Mi a' c) → ℤ) × ℕ) : Cs H :=
  if h : p.1 ∈ monomialCone (nr Mi a' c) then
    ιT H (chi H (Multiplicative.ofAdd (⟨p.1, h⟩ : Qc H))) * ιA H (AdjoinRoot.root _ ^ p.2)
  else 0

noncomputable def generators : Set (Cs H) :=
  gen H '' ({β | β ∈ monomialCone (nr Mi a' c) ∧ ∀ i, Φ Mi a' c β i < Mi i} ×ˢ Set.Iio d)

theorem generators_finite : (generators H).Finite :=
  ((box_finite Mi a' c).prod (Set.finite_Iio d)).image _

theorem mem_span_generators_of_lt (q : Qc H) (hq : ∀ i, Φ Mi a' c (q : Fin (latticeRank Mi a' c) → ℤ) i < Mi i) (b : As H) :
    ιT H (chi H (Multiplicative.ofAdd q)) * ιA H b ∈ Submodule.span (A ⊗[O] O') (generators H) := by
  have hmon : (Polynomial.X ^ d - Polynomial.C (u : A)).Monic := Polynomial.monic_X_pow_sub_C _ H.hd.ne'
  set pb := AdjoinRoot.powerBasis' hmon
  have hdim : pb.dim ≤ d := by
    change (Polynomial.X ^ d - Polynomial.C (u : A)).natDegree ≤ d
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d) (by simp))
  rw [← pb.basis.sum_repr b, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [pb.coe_basis, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul]
  have e : ιT H (chi H (Multiplicative.ofAdd q)) * (ιA H (AdjoinRoot.of _ (pb.basis.repr b k)) *
      ιA H (pb.gen ^ (k : ℕ))) = (pb.basis.repr b k ⊗ₜ[O] (1 : O')) •
        (ιT H (chi H (Multiplicative.ofAdd q)) * ιA H (AdjoinRoot.root _ ^ (k : ℕ))) := by
    rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.smul_eq_baseMap_mul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_tmul_one, show pb.gen = AdjoinRoot.root _ from rfl]; ring
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨((q : Fin (latticeRank Mi a' c) → ℤ), (k : ℕ)),
    ⟨⟨q.2, hq⟩, ?_⟩, ?_⟩)
  · exact lt_of_lt_of_le k.2 hdim
  · show gen H _ = _
    unfold gen
    rw [dif_pos q.2]

theorem exists_character_eq_boxCharacter_mul (q : Qc H) : ∃ (β : Qc H) (k : Fin r → ℕ), (∀ i, Φ Mi a' c (β : Fin (latticeRank Mi a' c) → ℤ) i < Mi i) ∧
    ιT H (chi H (Multiplicative.ofAdd q)) =
      ιT H (chi H (Multiplicative.ofAdd β)) * ιA H (∏ i, (vA H i * AdjoinRoot.of _ (x i)) ^ k i) := by
  obtain ⟨β, k, hβ, hβb, hq⟩ := exists_box Mi a' c H.hM H.hMi q.2
  refine ⟨⟨β, hβ⟩, k, hβb, ?_⟩
  have e : Multiplicative.ofAdd q = Multiplicative.ofAdd (⟨β, hβ⟩ : Qc H) * ∏ i, Multiplicative.ofAdd (εQ H i) ^ k i := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_pow, toAdd_prod, toAdd_ofAdd]
    apply Subtype.ext
    push_cast
    simpa [εQ] using hq
  rw [e, map_mul, map_mul, map_prod, map_prod, map_prod]
  simp only [map_pow, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_character_basisGen]

theorem mem_span_generators_mul (t : Ts H) : ∀ b : As H, ιT H t * ιA H b ∈ Submodule.span (A ⊗[O] O') (generators H) := by
  induction t using MvPolynomial.induction_on with
  | C b0 =>
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b0
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => intro b; rw [map_zero, map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
    | add f g hf hg => intro b; rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, add_mul]; exact Submodule.add_mem _ (hf b) (hg b)
    | single q o =>
      intro b
      change ιT H (cT H _) * _ ∈ _
      obtain ⟨β, k, hβ, hq⟩ := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.exists_character_eq_boxCharacter_mul H q
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.mk_single_eq_algebraMap_mul_character, map_mul, hq, mul_assoc, mul_assoc, ← map_mul]
      have e : ιT H (algebraMap O' (Ts H) o) * (ιT H (chi H (Multiplicative.ofAdd β)) *
          ιA H ((∏ i, (vA H i * AdjoinRoot.of _ (x i)) ^ k i) * b)) =
          ((1 : A) ⊗ₜ[O] o) • (ιT H (chi H (Multiplicative.ofAdd β)) *
            ιA H ((∏ i, (vA H i * AdjoinRoot.of _ (x i)) ^ k i) * b)) := by
        rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.smul_eq_baseMap_mul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_one_tmul]
      rw [e]
      exact Submodule.smul_mem _ _ (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.mem_span_generators_of_lt H β hβ _)
  | add p q hp hq => intro b; rw [RingHom.map_add, add_mul]; exact Submodule.add_mem _ (hp b) (hq b)
  | mul_X p j hp =>
    intro b
    rw [map_mul, show (MvPolynomial.X j : Ts H) = zT H j from rfl, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_smoothCoord, mul_assoc, ← map_mul]
    exact hp _

theorem moduleFinite : Module.Finite (A ⊗[O] O') (Cs H) := by
  refine ⟨⟨(Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.generators_finite H).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul t b =>
    rw [show t ⊗ₜ[Ps H] b = ιT H t * ιA H b by rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinInclusion_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]]
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.mem_span_generators_mul H t b
  | add z w hz hw => exact Submodule.add_mem _ hz hw

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
