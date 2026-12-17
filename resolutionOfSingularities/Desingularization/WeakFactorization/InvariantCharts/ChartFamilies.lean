import Desingularization.WeakFactorization.InvariantCharts.HomogenizedIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem map_mul_mem_span_image (F : GradedExtension k K L) {R : Subalgebra k K} {R' : Subalgebra k L} (hRR : R.map F.embedding ≤ R') {S : Set K}
    {x : K} (c : L) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : F.embedding x * c ∈ _root_.Desingularization.LogRegularModels.spanIn R' ((fun s => F.embedding s * c) '' S) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y w _ _ hy hw => rw [map_add, add_mul]; exact Submodule.add_mem _ hy hw
  | smul r y _ hy =>
    have hr : F.embedding (r : K) ∈ R' := hRR (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    have hsm : F.embedding (r • y) * c = (⟨F.embedding r, hr⟩ : R') • (F.embedding y * c) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, mul_assoc]
    rw [hsm]; exact Submodule.smul_mem _ _ hy

theorem exists_split_weight {a₁ a₂ n d e : ℕ} {a : ℚ} (h1 : (a₁ : ℚ) ≤ a) (h2 : a ≤ a₂) (hn : a₂ ≤ n)
    (hd : n.factorial * a.den ∣ d) (he : (e : ℚ) = a * d) : ∃ i j : ℕ, i + j = d ∧ i * a₁ + j * a₂ = e := by
  obtain ⟨δ, rfl⟩ : ∃ δ, a₂ = a₁ + δ := by
    have h12 : (a₁ : ℚ) ≤ a₂ := h1.trans h2
    have h12' : a₁ ≤ a₂ := by exact_mod_cast h12
    exact ⟨a₂ - a₁, by omega⟩
  have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have hE1 : a₁ * d ≤ e := by
    have : ((a₁ * d : ℕ) : ℚ) ≤ e := by
      push_cast; rw [he]; exact mul_le_mul_of_nonneg_right h1 hd0
    exact_mod_cast this
  have hE2 : e ≤ a₁ * d + δ * d := by
    have : (e : ℚ) ≤ ((a₁ * d + δ * d : ℕ) : ℚ) := by
      rw [he]; push_cast
      have h2' : a ≤ (a₁ : ℚ) + δ := by exact_mod_cast h2
      nlinarith
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos δ with hδ | hδ
  · subst hδ
    refine ⟨d, 0, by simp, ?_⟩
    simp only [zero_mul, add_zero] at hE2 ⊢
    rw [mul_comm]; exact le_antisymm hE1 hE2
  · obtain ⟨q, hq⟩ : δ ∣ n.factorial := Nat.dvd_factorial hδ (by omega)
    obtain ⟨m, hm⟩ := hd
    have hdiv : δ ∣ e - a₁ * d := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub hE1]
      refine ⟨q * m * (a.num - a₁ * a.den), ?_⟩
      have hnum : ((a.num : ℤ) : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
      have hq' : (n.factorial : ℚ) = δ * q := by exact_mod_cast hq
      have hm' : (d : ℚ) = n.factorial * a.den * m := by exact_mod_cast hm
      have key : (((e : ℤ) - ((a₁ * d : ℕ) : ℤ) : ℤ) : ℚ) = (((δ : ℤ) * (q * m * (a.num - a₁ * a.den)) : ℤ) : ℚ) := by
        push_cast
        rw [hnum, he, hm', hq']; ring
      exact_mod_cast key
    have hj : (e - a₁ * d) / δ * δ = e - a₁ * d := Nat.div_mul_cancel hdiv
    have hjd : (e - a₁ * d) / δ ≤ d := by
      apply Nat.div_le_of_le_mul
      omega
    refine ⟨d - (e - a₁ * d) / δ, (e - a₁ * d) / δ, Nat.sub_add_cancel hjd, ?_⟩
    zify [hjd, hE1] at hj ⊢
    linear_combination hj

section
variable (F : GradedExtension k K L)

private theorem isLocalRing_of_isLocalSubalgebra' {R' : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') : IsLocalRing R' := by
  have unit_of : ∀ y : R', _root_.Desingularization.LogRegularModels.IsUnitIn R' (y : L) → IsUnit y := by
    rintro y ⟨-, hy0, hyi⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hyi⟩, ?_⟩
    apply Subtype.ext
    simp [mul_inv_cancel₀ hy0]
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases hl x x.2 with h | h
  · exact Or.inl (unit_of x h)
  · exact Or.inr (unit_of (1 - x) (by simpa using h))

theorem exists_generator_in_set {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ} {R' : Subalgebra k L} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    {R : Subalgebra k K} (hRY : R ∈ Y) (ho : LiesOver F.embedding R' R) {c : ℕ} (hc : c ≤ n) {S : Set K}
    (hES : E c R = _root_.Desingularization.LogRegularModels.spanIn R S) {g : K} (hg : g ∈ E c R) (hg0 : g ≠ 0)
    (hγ : extendedIdeal F.embedding F.gradingElement Y E n R' = _root_.Desingularization.LogRegularModels.spanIn R' {F.embedding g * F.gradingElement ^ c}) :
    ∃ s ∈ S, extendedIdeal F.embedding F.gradingElement Y E n R' = _root_.Desingularization.LogRegularModels.spanIn R' {F.embedding s * F.gradingElement ^ c} := by
  classical
  have hz : F.gradingElement ≠ 0 := fun h => F.3 (h ▸ isAlgebraic_zero)
  have hγ0 : F.embedding g * F.gradingElement ^ c ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ F.embedding.injective).2 hg0) (pow_ne_zero _ hz)
  have hRR : R.map F.embedding ≤ R' := ho.1
  have hgS : g ∈ _root_.Desingularization.LogRegularModels.spanIn R S := hES ▸ hg
  have hγT := map_mul_mem_span_image F hRR (F.gradingElement ^ c) hgS
  have hT : ∀ s ∈ S, F.embedding s * F.gradingElement ^ c ∈
      _root_.Desingularization.LogRegularModels.spanIn R' {F.embedding g * F.gradingElement ^ c} := fun s hs => by
    rw [← hγ]
    exact homogenizedGenerator_mem F hRY ho hc (by rw [hES]; exact Submodule.subset_span hs)
  by_contra hne
  push Not at hne
  have hnot : ∀ s ∈ S, F.embedding g * F.gradingElement ^ c ∉
      _root_.Desingularization.LogRegularModels.spanIn R' {F.embedding s * F.gradingElement ^ c} := fun s hs hmem =>
    hne s hs (by rw [hγ]; exact span_singleton_eq_of_mem_mem hmem (hT s hs))
  haveI := isLocalRing_of_isLocalSubalgebra' hl
  let φ : R' →ₗ[R'] L := LinearMap.toSpanSingleton R' L (F.embedding g * F.gradingElement ^ c)
  have hle : Submodule.span R' ((fun s => F.embedding s * F.gradingElement ^ c) '' S) ≤
      Submodule.map φ (IsLocalRing.maximalIdeal R') := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (hT s hs)
    refine ⟨u, ?_, hu⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, rfl⟩
    apply hnot s hs
    refine Submodule.mem_span_singleton.2 ⟨(↑v⁻¹ : R'), ?_⟩
    rw [← hu, smul_smul, Units.inv_mul, one_smul]
  obtain ⟨r, hr, hrγ⟩ := hle hγT
  have hr1 : (r : L) = 1 := by
    have h' : (r : L) * (F.embedding g * F.gradingElement ^ c) = F.embedding g * F.gradingElement ^ c := hrγ
    exact (mul_eq_right₀ hγ0).1 h'
  have hr1' : r = 1 := Subtype.ext hr1
  exact (IsLocalRing.maximalIdeal.isMaximal R').ne_top ((Ideal.eq_top_iff_one _).2 (hr1' ▸ hr))

end

section
variable (k)
variable (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

def chartFamilyOfCover (s : Set (Subalgebra k K)) (S : Subalgebra k K → ℕ → Set K) (d e : ℕ) : Set (Subalgebra k L) :=
  {A | ∃ V ∈ s, ∃ p ∈ weightedTuples (S V) (a₀ + b₀ + 1) d e,
    A = chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)}

theorem slice_subset_iUnion_chartFamily (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {s : Set (Subalgebra k K)} {S : Subalgebra k K → ℕ → Set K}
    (hs : ∀ V ∈ s, Desingularization.LogRegularModels.IsAffineChart V ∧ _root_.Desingularization.LogRegularModels.spec V ⊆ Y) (hY : Y = ⋃ V ∈ s, _root_.Desingularization.LogRegularModels.spec V)
    (hSd : ∀ V ∈ s, ∀ c ≤ a₀ + b₀ + 1, (S V c).Finite ∧ S V c ⊆ BirationalCobordism.sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) ∧
      (∀ x ∈ S V c, x ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (S V c))
    {a : ℚ} {d e : ℕ} (hd : 0 < d) (hdiv : (a₀ + b₀ + 1).factorial * a.den ∣ d) (hea : (e : ℚ) = a * d) :
    quotientAtWeight k F Y a₀ b₀ J0 Jinf a ⊆ ⋃ A ∈ chartFamilyOfCover k F a₀ b₀ J0 Jinf s S d e, _root_.Desingularization.LogRegularModels.spec A := by
  classical
  intro R' hR'
  obtain ⟨hRB, a₁, ha₁, a₂, ha₂, h1, h2⟩ := hR'
  have hl := isLocal_of_mem_normalizedBlowup hRB
  obtain ⟨ha₁n, R₁, hR₁Y, ho₁, g₁, hg₁, hg₁0, hγ₁⟩ := ha₁
  obtain ⟨ha₂n, R₂, hR₂Y, ho₂, g₂, hg₂, hg₂0, hγ₂⟩ := ha₂
  obtain rfl : R₂ = R₁ := center_unique hH.is_variety hl hR₂Y hR₁Y ho₂ ho₁
  have hRU : R₂ ∈ ⋃ V ∈ s, _root_.Desingularization.LogRegularModels.spec V := hY ▸ hR₂Y
  simp only [Set.mem_iUnion] at hRU
  obtain ⟨V, hVs, hRV⟩ := hRU
  obtain ⟨hVaff, hVY⟩ := hs V hVs
  obtain ⟨s₁, hs₁, hγs₁⟩ := exists_generator_in_set F hl hR₂Y ho₁ ha₁n ((hSd V hVs a₁ ha₁n).2.2.2 R₂ hRV) hg₁ hg₁0 hγ₁
  obtain ⟨s₂, hs₂, hγs₂⟩ := exists_generator_in_set F hl hR₂Y ho₂ ha₂n ((hSd V hVs a₂ ha₂n).2.2.2 R₂ hRV) hg₂ hg₂0 hγ₂
  obtain ⟨i, j, rfl, hije⟩ := exists_split_weight h1 h2 ha₂n hdiv hea
  let p : (Fin (i + j) → ℕ) × (Fin (i + j) → K) :=
    (Fin.append (fun _ : Fin i => a₁) (fun _ : Fin j => a₂), Fin.append (fun _ : Fin i => s₁) (fun _ : Fin j => s₂))
  have hp : p ∈ weightedTuples (S V) (a₀ + b₀ + 1) (i + j) e := by
    refine ⟨fun l => ?_, ?_, fun l => ?_⟩
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [p, ha₁n, ha₂n]
    · simp [p, Fin.sum_univ_add, hije]
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [p, hs₁, hs₂]
  have hP := isProductOfSections_tupleMonomial F (fun c hc => (hSd V hVs c hc).2.1) (fun c hc => (hSd V hVs c hc).2.2.1) hp
  refine Set.mem_biUnion (x := chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1))
    (a₀ + b₀ + 1) (i + j) (tupleMonomial F p)) ⟨V, hVs, p, hp, rfl⟩ ?_
  rw [(hD hH V hVaff hVY (i + j) e hd _ hP).2.2]
  refine ⟨hRB, ⟨R₂, hRV, ho₁⟩, ?_⟩
  rw [homogenizedIdeal_pow_eq_span F hγs₁]
  have htm : tupleMonomial F p = (F.embedding s₁ * F.gradingElement ^ a₁) ^ i * (F.embedding s₂ * F.gradingElement ^ a₂) ^ j := by
    simp [tupleMonomial, p, Fin.prod_univ_add]
  rw [htm]
  have e12 := hγs₁.symm.trans hγs₂
  have h21 : F.embedding s₂ * F.gradingElement ^ a₂ ∈ _root_.Desingularization.LogRegularModels.spanIn R' {F.embedding s₁ * F.gradingElement ^ a₁} := by
    rw [e12]; exact Submodule.subset_span rfl
  have h12 : F.embedding s₁ * F.gradingElement ^ a₁ ∈ _root_.Desingularization.LogRegularModels.spanIn R' {F.embedding s₂ * F.gradingElement ^ a₂} := by
    rw [← e12]; exact Submodule.subset_span rfl
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 h21
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 h12
  have hu' : (u : L) * (F.embedding s₁ * F.gradingElement ^ a₁) = F.embedding s₂ * F.gradingElement ^ a₂ := hu
  have hv' : (v : L) * (F.embedding s₂ * F.gradingElement ^ a₂) = F.embedding s₁ * F.gradingElement ^ a₁ := hv
  apply span_singleton_eq_of_mem_mem
  · refine Submodule.mem_span_singleton.2 ⟨v ^ j, ?_⟩
    show ((v ^ j : R') : L) * ((F.embedding s₁ * F.gradingElement ^ a₁) ^ i * (F.embedding s₂ * F.gradingElement ^ a₂) ^ j) = _
    rw [SubmonoidClass.coe_pow, pow_add, ← hv']; ring
  · refine Submodule.mem_span_singleton.2 ⟨u ^ j, ?_⟩
    show ((u ^ j : R') : L) * (F.embedding s₁ * F.gradingElement ^ a₁) ^ (i + j) = _
    rw [SubmonoidClass.coe_pow, pow_add, ← hu']; ring

end

end Desingularization.WeakFactorization.InvariantCharts
