import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FinitenessOfStrata
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwaySubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
namespace GeneratedFaces
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isUnitIn_mono {R S : Subalgebra vk.integer K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

lemma isUnitIn_of_mul_left {R : Subalgebra vk.integer K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) :
    IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact R.mul_mem hy h.2.2

lemma span_subset_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : span R T ⊆ span S T := by
  suffices H : ∀ x, x ∈ Submodule.span R T → x ∈ span S T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S T).add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact mul_mem_span (h r.2) hx

lemma span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) :
    span S (span R T) = span S T := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (Submodule.span_le.mpr (span_subset_span_of_le h T)) hx
  · exact span_mono Submodule.subset_span

lemma coe_mem_span_of_mem_ideal_span {A : Subalgebra vk.integer K} {S : Set A} {z : A} (h : z ∈ Ideal.span S) :
    (z : K) ∈ span A ((↑) '' S) := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h2 : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) :=
    Submodule.mem_map.mpr ⟨z, h, by simp⟩
  rw [← e1] at h2
  exact h2

lemma radical_subset_radical_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : radical R T ⊆ radical S T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, span_subset_span_of_le h T hn⟩

lemma radical_subset_radical_of_subset {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ T') : radical R T ⊆ radical R T' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, span_mono h hn⟩

lemma mem_radical_iff_mem_radical_ideal_span {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) (z : R) :
    (z : K) ∈ radical R T ↔ z ∈ (Ideal.span {x : R | (x : K) ∈ T}).radical := by
  have hTi : T = (↑) '' {x : R | (x : K) ∈ T} := by
    ext t; constructor
    · intro ht; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, mem_ideal_span_of_mem_span ?_⟩
    rw [← hTi]; simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨z.2, n, ?_⟩
    have := coe_mem_span_of_mem_ideal_span hn
    rw [← hTi] at this; simpa using this

lemma span_radical_subset_radical {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) : span R (radical R T) ⊆ radical R T := by
  suffices H : ∀ x, x ∈ Submodule.span R (radical R T) → x ∈ radical R T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨R.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R T).zero_mem⟩
  | add x y _ _ hx hy =>
    have h1 := (mem_radical_iff_mem_radical_ideal_span hT ⟨x, hx.1⟩).mp hx
    have h2 := (mem_radical_iff_mem_radical_ideal_span hT ⟨y, hy.1⟩).mp hy
    exact (mem_radical_iff_mem_radical_ideal_span hT (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).mpr (Ideal.add_mem _ h1 h2)
  | smul r x _ hx =>
    have h1 := (mem_radical_iff_mem_radical_ideal_span hT ⟨x, hx.1⟩).mp hx
    rw [Subalgebra.smul_def]
    exact (mem_radical_iff_mem_radical_ideal_span hT (r * ⟨x, hx.1⟩)).mpr (Ideal.mul_mem_left _ r h1)

lemma exponent_eq_zero_of_isUnitIn_zpow {R : Subalgebra vk.integer K} {g : K} (hg : g ∈ R) (hg0 : g ≠ 0) (hgU : ¬ IsUnitIn R g)
    {n : ℤ} (h : IsUnitIn R (g ^ n)) : n = 0 := by
  rcases n with n | n
  · rcases n with _ | n
    · rfl
    · exfalso; apply hgU
      have e : g ^ (Int.ofNat (n + 1)) = g * g ^ n := by
        rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ, mul_comm]
      rw [e] at h
      exact isUnitIn_of_mul_left hg (R.pow_mem hg n) h
  · exfalso; apply hgU
    have e : g ^ (Int.negSucc n) = (g * g ^ n)⁻¹ := by
      rw [zpow_negSucc, pow_succ, mul_comm]
    rw [e] at h
    have h2 := isUnitIn_inv h
    rw [inv_inv] at h2
    exact isUnitIn_of_mul_left hg (R.pow_mem hg n) h2
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isUnitIn_pow {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

lemma isUnitIn_of_div {R : Subalgebra vk.integer K} {y e : K} (he : e ≠ 0) (h1 : IsUnitIn R (y / e)) (h2 : IsUnitIn R e) :
    IsUnitIn R y := by
  have h3 := isUnitIn_mul h1 h2
  rwa [div_mul_cancel₀ _ he] at h3

lemma isLocalSubalgebra_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {V : ModelSpace vk K} (hVv : IsSeparatedVariety V) {R : Subalgebra vk.integer K}
    (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hVv hR
  exact (hB.spec_iff.mp hRA).1

lemma pullback_eq_span_pullback_of_le (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K}
    (hX : IsSeparatedVariety X) (hπ₀ : IsCoherentIdealSheaf X π₀) (hVv : IsSeparatedVariety V) (hOv : IsOver V X)
    {R η : Subalgebra vk.integer K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) :
    pullback X π₀ η = span η (pullback X π₀ R) := by
  obtain ⟨R₀, hR₀X, hRR₀⟩ := hOv R hR
  obtain ⟨B, -, hR₀B, hBX⟩ := hV.pt hX hR₀X
  have hLR := isLocalSubalgebra_of_mem hB hV hVv hR
  have hLη := isLocalSubalgebra_of_mem hB hV hVv hη
  have hBR₀ : B ≤ R₀ := (hB.spec_iff.mp hR₀B).2.1
  have hBη : B ≤ η := fun x hx => hRη (hRR₀.1 (hBR₀ hx))
  obtain ⟨R₂, ⟨hR₂B, hηR₂⟩, -⟩ := hB.centre hLη hBη
  have hBR₂ : B ≤ R₂ := (hB.spec_iff.mp hR₂B).2.1
  have hR₀R₂ : R₀ ≤ R₂ := by
    intro z hz
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.mp hR₀B).2.2 z hz
    have hbU2 : IsUnitIn R₂ b := by
      by_contra hn
      have h1 : b ∈ nonunitsIn η := hηR₂.2 ⟨hBR₂ hb, hn⟩
      exact h1.2 (isUnitIn_mono hRη (isUnitIn_mono hRR₀.1 hbU))
    rw [div_eq_mul_inv]
    exact R₂.mul_mem (hBR₂ ha) hbU2.2.2
  have e1 := hI.pull_at (J := π₀) hX (hBX hR₂B) hLη hηR₂
  have e2 := hI.pull_at (J := π₀) hX hR₀X hLR hRR₀
  have e3 := hI.gen hX hπ₀ hR₀X (hBX hR₂B) hR₀R₂
  rw [e1, e2, e3, span_span_of_le hηR₂.1, span_span_of_le hRη]

lemma mem_monomials_pullback_of_le_of_isOver (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K}
    (hX : IsSeparatedVariety X) (hπ₀ : IsCoherentIdealSheaf X π₀) (hVv : IsSeparatedVariety V) (hOv : IsOver V X)
    {R η : Subalgebra vk.integer K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) {m : K}
    (hm : m ∈ monomials (pullback X π₀) R) : m ∈ monomials (pullback X π₀) η := by
  refine ⟨hRη hm.1, hm.2.1, ?_⟩
  rw [pullback_eq_span_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hη hRη]
  have hmη : ({m} : Set K) ⊆ η := by
    intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hRη hm.1
  intro f hf
  exact span_radical_subset_radical hmη (span_mono (fun g hg => radical_subset_radical_of_le hRη _ (hm.2.2 hg)) hf)

lemma ord_eq_zero_of_isUnitIn {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn ξ x) : ord π ξ x = 0 := by
  unfold ord
  split_ifs with h
  · obtain ⟨g, hg, hgU, -, hxg⟩ := h.choose_spec
    have h1 := isUnitIn_div hx hxg
    have e1 : x / (x / g ^ h.choose) = g ^ h.choose := by field_simp [hx.2.1]
    rw [e1] at h1
    exact exponent_eq_zero_of_isUnitIn_zpow hg.1 hg.2.1 hgU h1
  · rfl

lemma isUnitIn_of_ord_eq_zero {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} (hξ : IsBoundaryComponent π ξ) {x : K} (hx : x ∈ monomials π ξ)
    (h0 : ord π ξ x = 0) : IsUnitIn ξ x := by
  obtain ⟨-, g, hg, hgU, hall⟩ := hξ
  obtain ⟨n, hn⟩ := hall x hx
  have h : ∃ n : ℤ, ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg, hgU, hall, by rw [zpow_natCast]; exact hn⟩
  unfold ord at h0
  rw [dif_pos h] at h0
  obtain ⟨g', -, -, -, hxg⟩ := h.choose_spec
  rw [h0, zpow_zero, div_one] at hxg
  exact hxg

lemma exists_isUnitIn_div_monomialTerm_of_isLogChart (hCG : LogCharts.PointsOfLogChartGood vk) (hMF : LogCharts.MonomialEqUnitMulTerm vk) {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : LogCharts.IsLogChart π A e Q y W a₀) {η : Subalgebra vk.integer K} (hη : η ∈ spec A) {m : K} (hm : m ∈ monomials π η) :
    ∃ a ∈ Q, a.1 ≠ 0 ∧ IsUnitIn η (m / monomialTerm e a) := by
  have hPt : IsPoint η := ⟨A, hL.1, hη⟩
  obtain ⟨C, φ, -, -, hCQ, -⟩ := hCG K π A r c d e Q y W a₀ hL η hη
  obtain ⟨b, hb, hb0, hbU⟩ := hMF K π η hPt C m hm
  obtain ⟨a, ha, f, hf, ha1, hf1, hfU, haU⟩ := hCQ b hb hb0
  have hc0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e hb0
  have ha0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e ha1
  have hf0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hf1
  refine ⟨a, ha, ha1, ?_⟩
  have h1 := isUnitIn_div (isUnitIn_mul hbU haU) hfU
  have h2 : m / monomialTerm C.e b * (monomialTerm C.e b * monomialTerm e f / monomialTerm e a) / monomialTerm e f = m / monomialTerm e a := by
    field_simp
  rwa [h2] at h1

def faceGeneratedBy {r : ℕ} (Q : Set (k × (Fin r → ℤ))) (a : k × (Fin r → ℤ)) : Set (k × (Fin r → ℤ)) :=
  {b | b ∈ Q ∧ ∃ n : ℕ, ∃ c ∈ Q, (a.1 ^ n, n • a.2) = (b.1 * c.1, b.2 + c.2)}

lemma faceGeneratedBy_subset {r : ℕ} (Q : Set (k × (Fin r → ℤ))) (a : k × (Fin r → ℤ)) : faceGeneratedBy Q a ⊆ Q := fun _ hb => hb.1

lemma one_zero_mem_faceGeneratedBy {r m : ℕ} (t : Fin m → Fin r → kˣ) (a : k × (Fin r → ℤ)) :
    ((1 : k), (0 : Fin r → ℤ)) ∈ faceGeneratedBy (polytopeMonoid vk t) a :=
  ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, 0, (1, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, by simp⟩

lemma mem_faceGeneratedBy_self {r m : ℕ} (t : Fin m → Fin r → kˣ) {a : k × (Fin r → ℤ)} (ha : a ∈ polytopeMonoid vk t) :
    a ∈ faceGeneratedBy (polytopeMonoid vk t) a :=
  ⟨ha, 1, (1, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, by simp⟩

lemma mul_mem_faceGeneratedBy {r m : ℕ} (t : Fin m → Fin r → kˣ) (a : k × (Fin r → ℤ)) :
    ∀ b ∈ faceGeneratedBy (polytopeMonoid vk t) a, ∀ b' ∈ faceGeneratedBy (polytopeMonoid vk t) a, (b.1 * b'.1, b.2 + b'.2) ∈ faceGeneratedBy (polytopeMonoid vk t) a := by
  rintro b1 ⟨hb1, n1, c1, hc1, e1⟩ b2 ⟨hb2, n2, c2, hc2, e2⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hb1 hb2, n1 + n2, (c1.1 * c2.1, c1.2 + c2.2), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hc1 hc2, ?_⟩
  have e11 := congrArg Prod.fst e1
  have e12 := congrArg Prod.snd e1
  have e21 := congrArg Prod.fst e2
  have e22 := congrArg Prod.snd e2
  simp only at e11 e12 e21 e22
  refine Prod.ext ?_ ?_
  · show a.1 ^ (n1 + n2) = b1.1 * b2.1 * (c1.1 * c2.1)
    rw [pow_add, e11, e21]; ring
  · show (n1 + n2) • a.2 = b1.2 + b2.2 + (c1.2 + c2.2)
    rw [add_smul, e12, e22]; abel

lemma mem_faceGeneratedBy_of_mul_mem {r m : ℕ} (t : Fin m → Fin r → kˣ) (a : k × (Fin r → ℤ)) :
    ∀ b ∈ polytopeMonoid vk t, ∀ b' ∈ polytopeMonoid vk t, (b.1 * b'.1, b.2 + b'.2) ∈ faceGeneratedBy (polytopeMonoid vk t) a → b ∈ faceGeneratedBy (polytopeMonoid vk t) a := by
  rintro b hb b' hb' ⟨-, n, c, hc, e⟩
  refine ⟨hb, n, (b'.1 * c.1, b'.2 + c.2), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hb' hc, ?_⟩
  rw [e]
  exact Prod.ext (mul_assoc _ _ _) (add_assoc _ _ _)

lemma mem_faceGeneratedBy_of_inv_mem {r m : ℕ} (t : Fin m → Fin r → kˣ) (a : k × (Fin r → ℤ)) {b : k × (Fin r → ℤ)} (hb : b ∈ polytopeMonoid vk t)
    (hb0 : b.1 ≠ 0) (hb' : (b.1⁻¹, -b.2) ∈ polytopeMonoid vk t) : b ∈ faceGeneratedBy (polytopeMonoid vk t) a :=
  ⟨hb, 0, _, hb', by simp [hb0]⟩

lemma isUnitIn_monomialTerm_of_mem_faceGeneratedBy {r : ℕ} {Q : Set (k × (Fin r → ℤ))} {a : k × (Fin r → ℤ)} {e : Fin r → Kˣ}
    {ξ : Subalgebra vk.integer K} (hQ : ∀ b ∈ Q, monomialTerm e b ∈ ξ) (ha : IsUnitIn ξ (monomialTerm e a)) {b : k × (Fin r → ℤ)}
    (hb : b ∈ faceGeneratedBy Q a) : IsUnitIn ξ (monomialTerm e b) := by
  obtain ⟨hb, n, c, hc, e1⟩ := hb
  have h1 : IsUnitIn ξ (monomialTerm e (a.1 ^ n, n • a.2)) := by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow]; exact isUnitIn_pow ha n
  rw [e1, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at h1
  exact isUnitIn_of_mul_left (hQ b hb) (hQ c hc) h1

lemma ne_zero_of_mem_faceGeneratedBy {r : ℕ} {Q : Set (k × (Fin r → ℤ))} {a : k × (Fin r → ℤ)} (ha : a.1 ≠ 0) {b : k × (Fin r → ℤ)}
    (hb : b ∈ faceGeneratedBy Q a) : b.1 ≠ 0 := by
  obtain ⟨-, n, c, -, e1⟩ := hb
  have e11 := congrArg Prod.fst e1
  simp only at e11
  intro h
  rw [h, zero_mul] at e11
  exact pow_ne_zero n ha e11

lemma monomialTerm_mem_of_isPoint (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hPt : IsPoint R) (hπ : π R ⊆ R)
    (C : LogCoordinates R (π R)) : ∀ b ∈ C.monoid, monomialTerm C.e b ∈ R := by
  intro b hb
  by_cases h : b.1 = 0
  · rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_eq_zero _ h]; exact R.zero_mem
  · exact (hTermMemMonomialsAndNonUnitIff K π R hPt hπ C b hb h).1.1
end
end GeneratedFaces
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
