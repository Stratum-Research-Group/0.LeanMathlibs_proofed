import Desingularization.WeakFactorization.InvariantCharts.MonomialQuotients
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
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

private theorem hzi_coe_ne_zero {A : Subalgebra k L} {p : Ideal A} {s : A} (hs : s ∉ p) : (s : L) ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := Subtype.ext (by simpa using h0)
  rw [this]
  exact p.zero_mem

private theorem hzi_exists_rep {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {x : L}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ x = (a : L) * (s : L)⁻¹ := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    have h0 := hzi_coe_ne_zero hs
    have h0' := hzi_coe_ne_zero hs'
    refine ⟨a * s' + a' * s, s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    push_cast
    rw [mul_inv]
    ring

private theorem hzi_isUnitIn_loc {A : Subalgebra k L} {p : Ideal A} {a s : A} (ha : a ∉ p) (hs : s ∉ p) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) ((a : L) * (s : L)⁻¹) := by
  have hA : ∀ b : A, (b : L) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := fun b => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl b.2)
  have hI : ∀ b : A, b ∉ p → (b : L)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := fun b hb => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  refine ⟨mul_mem (hA a) (hI s hs), mul_ne_zero (hzi_coe_ne_zero ha) (inv_ne_zero (hzi_coe_ne_zero hs)), ?_⟩
  rw [mul_inv, inv_inv]
  exact mul_mem (hI a ha) (hA s)

theorem isLocal_of_mem_normalizedBlowup {W : _root_.Desingularization.LogRegularModels.Model k L} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k L} {R' : Subalgebra k L} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
  obtain ⟨R, -, j, -, -, A, -, hspec, -⟩ := h
  obtain ⟨p, hp, rfl⟩ := hspec
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := hzi_exists_rep hp hx
  by_cases ha : a ∈ p
  · right
    have hsa : s - a ∉ p := fun h' => hs (by simpa using p.add_mem h' ha)
    have : (1 : L) - (a : L) * (s : L)⁻¹ = ((s - a : A) : L) * (s : L)⁻¹ := by
      push_cast
      rw [sub_mul, mul_inv_cancel₀ (hzi_coe_ne_zero hs)]
    rw [this]
    exact hzi_isUnitIn_loc hsa hs
  · left
    exact hzi_isUnitIn_loc ha hs

theorem isUnitIn_comap_of_isUnitIn_map {i : K →ₐ[k] L} {R' : Subalgebra k L} {x : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R' (i x)) : _root_.Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(Subalgebra.mem_comap _ _ _).mpr h1, fun hx => h2 (by rw [hx, map_zero]), ?_⟩
  rw [Subalgebra.mem_comap, map_inv₀]
  exact h3

theorem isLocal_comap {i : K →ₐ[k] L} {R' : Subalgebra k L} (h : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) ((Subalgebra.mem_comap _ _ _).mp hx) with h1 | h1
  · exact Or.inl (isUnitIn_comap_of_isUnitIn_map h1)
  · right
    apply isUnitIn_comap_of_isUnitIn_map
    rw [map_sub, map_one]
    exact h1

theorem dominates_comap_of_liesOver {i : K →ₐ[k] L} {R' : Subalgebra k L} {R : Subalgebra k K} (h : LiesOver i R' R) :
    _root_.Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  have hinj : Function.Injective i := i.toRingHom.injective
  obtain ⟨hle, hnu⟩ := h
  refine ⟨fun x hx => hle ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hxu⟩
  have hmap : i x ∈ R.map i := ⟨x, hxR, rfl⟩
  have hnot : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) := by
    rintro ⟨-, h0, hinv⟩
    apply hxu
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.mp hinv
    refine ⟨hxR, fun hx0 => h0 (by rw [hx0, map_zero]), ?_⟩
    have hyx' : y = x⁻¹ := hinj (by rw [hyx, map_inv₀])
    rw [← hyx']
    exact hy
  obtain ⟨-, hR'⟩ := hnu ⟨hmap, hnot⟩
  refine ⟨(Subalgebra.mem_comap _ _ _).mpr (hle hmap), fun hu => hR' ⟨hu.1, (map_ne_zero i).mpr hu.2.1, ?_⟩⟩
  have h3 := hu.2.2
  rw [Subalgebra.mem_comap, map_inv₀] at h3
  exact h3

private theorem hzi_isUnit_of_isUnitIn {S : Subalgebra k K} (a : S.toSubring)
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn S (a : K)) : IsUnit a :=
  isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, h.2.2⟩, by ext; simp [h.2.1]⟩

private theorem hzi_dominates_trans {O S R : Subalgebra k K} (h₁ : _root_.Desingularization.LogRegularModels.Dominates O S)
    (h₂ : _root_.Desingularization.LogRegularModels.Dominates S R) : _root_.Desingularization.LogRegularModels.Dominates O R :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

private theorem hzi_exists_valuation {S : Subalgebra k K} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ _root_.Desingularization.LogRegularModels.Dominates O S := by
  haveI : IsLocalRing S.toSubring := IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => by
    rcases hS a.1 a.2 with h | h
    · exact Or.inl (hzi_isUnit_of_isUnitIn a h)
    · exact Or.inr (hzi_isUnit_of_isUnitIn (1 - a) (by simpa using h)))
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk S.toSubring)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxS, hxu⟩
  refine ⟨hle hxS, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨x⁻¹, hu.2.2⟩, by ext; simp [hu.2.1]⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hunit)
  have hb' : x * (b : K) = 1 := congrArg Subtype.val hb
  refine ⟨hxS, hu.2.1, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hb']
  exact b.2

theorem center_unique {i : K →ₐ[k] L} {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R' : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ Y) (h₂ : R₂ ∈ Y) (o₁ : LiesOver i R' R₁)
    (o₂ : LiesOver i R' R₂) : R₁ = R₂ := by
  obtain ⟨O, hO, hdO⟩ := hzi_exists_valuation (isLocal_comap (i := i) hl)
  exact hY.2 R₁ h₁ R₂ h₂ O hO (hzi_dominates_trans hdO (dominates_comap_of_liesOver o₁))
    (hzi_dominates_trans hdO (dominates_comap_of_liesOver o₂))

section
variable (F : GradedExtension k K L)

private theorem hzi_gradingElement_ne_zero : F.gradingElement ≠ 0 := by
  intro h0
  apply F.transcendental
  rw [h0]
  exact isAlgebraic_zero

theorem homogenizedGenerator_mem {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ} {R' : Subalgebra k L} {R : Subalgebra k K}
    (hR : R ∈ Y) (ho : LiesOver F.embedding R' R) {c : ℕ} (hc : c ≤ n) {g : K} (hg : g ∈ E c R) :
    F.embedding g * F.gradingElement ^ c ∈ extendedIdeal F.embedding F.gradingElement Y E n R' := by
  unfold extendedIdeal
  apply Submodule.subset_span
  exact ⟨c, hc, R, hR, ho, g, hg, by rw [one_mul, zpow_natCast]⟩

theorem span_singleton_pow {R' : Subalgebra k L} (γ : L) (d : ℕ) :
    (Submodule.span R' {γ} ^ d : Submodule R' L) = Submodule.span R' {γ ^ d} := by
  induction d with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem span_spanSingleton_pow {R' : Subalgebra k L} {γ : L} (d : ℕ) :
    (Submodule.span R' (_root_.Desingularization.LogRegularModels.spanIn R' {γ}) ^ d : Submodule R' L) = Submodule.span R' {γ ^ d} := by
  have h : Submodule.span R' (_root_.Desingularization.LogRegularModels.spanIn R' {γ}) = Submodule.span R' {γ} :=
    Submodule.span_eq _
  rw [h]
  exact span_singleton_pow γ d

theorem span_singleton_eq_of_mem_mem {R' : Subalgebra k L} {x y : L} (hxy : x ∈ _root_.Desingularization.LogRegularModels.spanIn R' {y}) (hyx : y ∈ _root_.Desingularization.LogRegularModels.spanIn R' {x}) :
    _root_.Desingularization.LogRegularModels.spanIn R' {x} = _root_.Desingularization.LogRegularModels.spanIn R' {y} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  congr 1
  apply le_antisymm
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hxy
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hyx

theorem generator_mem_span_factor {R' : Subalgebra k L} {γ : L} (hγ : γ ≠ 0) {d : ℕ} (φ : Fin d → L)
    (hφ : ∀ l, φ l ∈ _root_.Desingularization.LogRegularModels.spanIn R' {γ}) (hd : γ ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R' {∏ l, φ l}) : ∀ l, γ ∈ _root_.Desingularization.LogRegularModels.spanIn R' {φ l} := by
  intro l
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton] at *
  choose r hr using hφ
  obtain ⟨s, hs⟩ := hd
  have hr' : ∀ m, (r m : L) * γ = φ m := fun m => by rw [← hr m, Subalgebra.smul_def, smul_eq_mul]
  rw [Subalgebra.smul_def, smul_eq_mul] at hs
  have hprod : ∏ m, φ m = (∏ m, (r m : L)) * γ ^ d := by
    simp_rw [← hr', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hone : (s : L) * ∏ m, (r m : L) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero d hγ)
    rw [one_mul, mul_assoc, ← hprod, hs]
  refine ⟨⟨(s : L) * ∏ m ∈ Finset.univ.erase l, (r m : L), mul_mem s.2 (prod_mem fun m _ => (r m).2)⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, ← hr' l]
  calc ((s : L) * ∏ m ∈ Finset.univ.erase l, (r m : L)) * ((r l : L) * γ)
      = ((s : L) * ((r l : L) * ∏ m ∈ Finset.univ.erase l, (r m : L))) * γ := by ring
    _ = γ := by rw [Finset.mul_prod_erase Finset.univ (fun m => (r m : L)) (Finset.mem_univ l), hone, one_mul]

theorem homogenizedIdeal_pow_eq_span {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ} {R' : Subalgebra k L} {γ : L}
    (hγ : extendedIdeal F.embedding F.gradingElement Y E n R' = _root_.Desingularization.LogRegularModels.spanIn R' {γ}) (d : ℕ) :
    Desingularization.SemistableReduction.BallPresentations.powIdeal (extendedIdeal F.embedding F.gradingElement Y E n) d R' = _root_.Desingularization.LogRegularModels.spanIn R' {γ ^ d} := by
  unfold Desingularization.SemistableReduction.BallPresentations.powIdeal
  rw [hγ, span_spanSingleton_pow d]
  rfl

end

section
variable (k)
variable (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem spec_chartAlgebra_subset_slice (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D)
    (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y)
    {d e : ℕ} (hd : 0 < d) {h : L} (hP : IsProductOfSections F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e h)
    {a : ℚ} (hea : (e : ℚ) = a * d) :
    _root_.Desingularization.LogRegularModels.spec (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d h) ⊆ quotientAtWeight k F Y a₀ b₀ J0 Jinf a := by
  intro R' hR'
  obtain ⟨-, -, hspec⟩ := hD hH V hV hVY d e hd h hP
  rw [hspec] at hR'
  obtain ⟨hB, ⟨R, hRV, hlies⟩, hpow⟩ := hR'
  obtain ⟨a', ha'⟩ := hE hH R' hB
  obtain ⟨-, R₀, -, -, g₀, -, hg₀0, hγ⟩ := ha'
  have hγ0 : F.embedding g₀ * F.gradingElement ^ a' ≠ 0 :=
    mul_ne_zero ((map_ne_zero F.embedding).mpr hg₀0) (pow_ne_zero _ (hzi_gradingElement_ne_zero F))
  have hpow' := homogenizedIdeal_pow_eq_span F hγ d
  rw [hpow] at hpow'
  obtain ⟨as, has, hsum, g, hg, hg0, rfl⟩ := hP
  have hmem : ∀ l, F.embedding (g l) * F.gradingElement ^ as l ∈
      _root_.Desingularization.LogRegularModels.spanIn R' {F.embedding g₀ * F.gradingElement ^ a'} := fun l => by
    rw [← hγ]
    exact homogenizedGenerator_mem F (hVY hRV) hlies (has l) ((hg l).2 R hRV)
  have hγd : (F.embedding g₀ * F.gradingElement ^ a') ^ d ∈
      _root_.Desingularization.LogRegularModels.spanIn R' {∏ l, (F.embedding (g l) * F.gradingElement ^ as l)} := by
    rw [hpow']
    exact Submodule.mem_span_singleton_self _
  have hgen := generator_mem_span_factor hγ0 (fun l => F.embedding (g l) * F.gradingElement ^ as l) hmem hγd
  have hw : ∀ l, as l ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R' :=
    fun l => ⟨has l, R, hVY hRV, hlies, g l, (hg l).2 R hRV, hg0 l, by
      rw [hγ]; exact span_singleton_eq_of_mem_mem (hgen l) (hmem l)⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hsumQ : ∑ l, (as l : ℚ) = ∑ _l : Fin d, a := by
    rw [← Nat.cast_sum, hsum, hea, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  obtain ⟨l₁, -, hl₁⟩ := Finset.exists_le_of_sum_le hne hsumQ.le
  obtain ⟨l₂, -, hl₂⟩ := Finset.exists_le_of_sum_le hne hsumQ.ge
  exact ⟨hB, as l₁, hw l₁, as l₂, hw l₂, hl₁, hl₂⟩

end

end Desingularization.WeakFactorization.InvariantCharts
