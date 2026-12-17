import Desingularization.SemistableReduction.SeriesFamilies.KernelVectorMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ Desingularization.LogRegularModels.localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at *
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact (Submodule.span S T).smul_mem (⟨r, h r.2⟩ : S) a

theorem mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {c y : K} (hc : c ∈ R)
    (hy : y ∈ Desingularization.LogRegularModels.spanIn R T) : c * y ∈ Desingularization.LogRegularModels.spanIn R T :=
  (Submodule.span R T).smul_mem (⟨c, hc⟩ : R) hy

theorem mem_spanIn_singleton_iff {S : Subalgebra k K} {n f : K} :
    f ∈ Desingularization.LogRegularModels.spanIn S {n} ↔ ∃ a ∈ S, f = a * n := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_subset_radical {S S' : Subalgebra k K} (hle : S ≤ S') {n : K} {I : Set K}
    (hI : I ⊆ Desingularization.LogRegularModels.radical S {n}) (hn : n ∈ S) : Desingularization.LogRegularModels.spanIn S' I ⊆ Desingularization.LogRegularModels.radical S' {n} := by
  classical
  let n' : S' := ⟨n, hle hn⟩
  let J : Ideal S' := (Ideal.span {n'}).radical
  have key : ∀ f : S', f ∈ J ↔ (f : K) ∈ Desingularization.LogRegularModels.radical S' {n} := by
    intro f
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨f.2, m, mem_spanIn_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
      have := congrArg (fun x : S' => (x : K)) ha
      simpa [n'] using this.symm
    · rintro ⟨_, m, hm⟩
      obtain ⟨a, ha, he⟩ := mem_spanIn_singleton_iff.1 hm
      refine ⟨m, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
      simp [n', he]
  intro f hf
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxS, m, hm⟩ := hI hx
    obtain ⟨a, ha, he⟩ := mem_spanIn_singleton_iff.1 hm
    exact ⟨hle hxS, m, mem_spanIn_singleton_iff.2 ⟨a, hle ha, he⟩⟩
  | zero => exact ⟨S'.zero_mem, 1, mem_spanIn_singleton_iff.2 ⟨0, S'.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy =>
    have := J.add_mem ((key ⟨x, hx.1⟩).2 hx) ((key ⟨y, hy.1⟩).2 hy)
    simpa using (key _).1 this
  | smul a x _ hx =>
    have := J.mul_mem_left a ((key ⟨x, hx.1⟩).2 hx)
    simpa [Subalgebra.smul_def] using (key _).1 this

theorem mem_monomials_of_mem_monomials_pull_of_le {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π) {O z R₁ : Subalgebra k K}
    (hO : Desingularization.LogRegularModels.IsAffineChart O) (hOX : Desingularization.LogRegularModels.spec O ⊆ X) (hz : z ∈ Desingularization.LogRegularModels.spec O) (hR₁ : R₁ ∈ Desingularization.LogRegularModels.spec O) (hle : z ≤ R₁)
    {n : K} (hn : n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π) z) : n ∈ Desingularization.LogRegularModels.monomials π R₁ := by
  obtain ⟨S, -, -, -, hS⟩ := hπ O hO hOX
  refine ⟨hle hn.1, hn.2.1, ?_⟩
  rw [hS R₁ hR₁]
  refine spanIn_subset_radical hle (fun s hs => hn.2.2 ?_) hn.1
  apply Submodule.subset_span
  refine ⟨z, hOX hz, ⟨le_refl _, subset_refl _⟩, ?_⟩
  rw [hS z hz]
  exact Submodule.subset_span hs

theorem exists_pow_mul_mem_of_forall_mem_localizationAt {z' : Subalgebra k K} (g : z') (y : K)
    (h : ∀ P : Ideal z', P.IsPrime → g ∉ P → y ∈ Desingularization.LogRegularModels.localizationAt z' P) : ∃ M : ℕ, (g : K) ^ M * y ∈ z' := by
  let I : Ideal z' :=
    { carrier := {s | (s : K) * y ∈ z'}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : z') : K) * y ∈ z'
        push_cast
        rw [add_mul]
        exact z'.add_mem ha hb
      zero_mem' := by
        show ((0 : z') : K) * y ∈ z'
        simp
      smul_mem' := fun c {s} hs => by
        show ((c * s : z') : K) * y ∈ z'
        push_cast
        rw [mul_assoc]
        exact z'.mul_mem c.2 hs }
  by_contra hno
  push_neg at hno
  have hg : g ∉ I.radical := by
    rintro ⟨M, hM⟩
    apply hno M
    have : ((g ^ M : z') : K) * y ∈ z' := hM
    simpa using this
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hg
  push_neg at hg
  obtain ⟨J, ⟨hLe, hJ⟩, hgJ⟩ := hg
  obtain ⟨a, b, hb, hy⟩ := (mem_localizationAt_iff hJ).1 (h J hJ hgJ)
  apply hb
  apply hLe
  show (b : K) * y ∈ z'
  rw [hy, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  exact a.2

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K')

theorem mem_residueImage {R : Subalgebra k K} (hR : R ≤ ξ) {s : K} (hs : s ∈ R) :
    ρ ⟨s, hR hs⟩ ∈ residueImage ρ R :=
  ⟨⟨s, hR hs⟩, hs, rfl⟩

theorem exists_mem_of_mem_residueImage {R : Subalgebra k K} {y : K'} (hy : y ∈ residueImage ρ R) :
    ∃ s : ξ, (s : K) ∈ R ∧ ρ s = y := by
  obtain ⟨s, hs, rfl⟩ := hy
  exact ⟨s, hs, rfl⟩

theorem isUnitIn_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra k K} (hR : R ≤ ξ) {s : K} (hs : Desingularization.LogRegularModels.IsUnitIn R s) :
    Desingularization.LogRegularModels.IsUnitIn (residueImage ρ R) (ρ ⟨s, hR hs.1⟩) := by
  have hsξ : Desingularization.LogRegularModels.IsUnitIn ξ s := ⟨hR hs.1, hs.2.1, hR hs.2.2⟩
  refine ⟨mem_residueImage ρ hR hs.1, fun h0 => ((hres.2 _).1 h0) hsξ, ?_⟩
  have e : (ρ ⟨s, hR hs.1⟩)⁻¹ = ρ ⟨s⁻¹, hR hs.2.2⟩ := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [← map_mul, show (⟨s, hR hs.1⟩ * ⟨s⁻¹, hR hs.2.2⟩ : ξ) = 1 from
      Subtype.ext (mul_inv_cancel₀ hs.2.1), map_one]
  rw [e]
  exact mem_residueImage ρ hR hs.2.2

theorem mem_nonUnits_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra k K} (hR : R ≤ ξ) (hloc : IsLocalSubalgebra R) {s : K}
    (hs : s ∈ Desingularization.LogRegularModels.nonUnits R) : ρ ⟨s, hR hs.1⟩ ∈ Desingularization.LogRegularModels.nonUnits (residueImage ρ R) := by
  refine ⟨mem_residueImage ρ hR hs.1, fun hu => hs.2 ?_⟩
  obtain ⟨h, hhR, hh⟩ := exists_mem_of_mem_residueImage ρ hu.2.2
  have h1 : ρ (⟨s, hR hs.1⟩ * h) = 1 := by rw [map_mul, hh, mul_inv_cancel₀ hu.2.1]
  have hsh : s * (h : K) ∈ R := R.mul_mem hs.1 hhR
  have hnot : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (s * (h : K) - 1) := by
    have := (hres.2 (⟨s, hR hs.1⟩ * h - 1)).1 (by rw [map_sub, h1, map_one, sub_self])
    simpa using this
  rcases hloc (s * h) hsh with hu1 | hu1
  · refine ⟨hs.1, fun h0 => hu1.2.1 (by rw [h0, zero_mul]), ?_⟩
    have : s⁻¹ = h * (s * h)⁻¹ := by
      have hs0 : s ≠ 0 := fun h0 => hu1.2.1 (by rw [h0, zero_mul])
      have hh0 : (h : K) ≠ 0 := fun h0 => hu1.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [this]
    exact R.mul_mem hhR hu1.2.2
  · exfalso
    apply hnot
    have hu2 : Desingularization.LogRegularModels.IsUnitIn ξ (1 - s * h) := ⟨hR hu1.1, hu1.2.1, hR hu1.2.2⟩
    refine ⟨ξ.sub_mem (ξ.mul_mem (hR hs.1) h.2) ξ.one_mem,
      fun h0 => hu2.2.1 (by rw [← neg_sub, h0, neg_zero]), ?_⟩
    rw [← neg_sub, inv_neg]
    exact ξ.neg_mem hu2.2.2

theorem isUnitIn_of_dominates_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra k K} (hR : R ≤ ξ) (hloc : IsLocalSubalgebra R)
    {R' : Subalgebra k K'} (hdom : Desingularization.LogRegularModels.Dominates R' (residueImage ρ R)) {s : K} (hs : s ∈ R)
    (hu : Desingularization.LogRegularModels.IsUnitIn R' (ρ ⟨s, hR hs⟩)) : Desingularization.LogRegularModels.IsUnitIn R s := by
  by_contra hn
  exact (hdom.2 (mem_nonUnits_residueImage ρ hres hR hloc ⟨hs, hn⟩)).2 hu

theorem le_of_dominates_residueImage (hres : IsResidueMap ξ ρ) {O z R₁ : Subalgebra k K} {z' R₁' : Subalgebra k K'}
    (hzO : IsLocalizationOf O z) (hOR : O ≤ R₁) (hR₁ξ : R₁ ≤ ξ) (hR₁loc : IsLocalSubalgebra R₁) (hzξ : z ≤ ξ)
    (hz'z : residueImage ρ z ≤ z') (hz'R : z' ≤ R₁') (hdom : Desingularization.LogRegularModels.Dominates R₁' (residueImage ρ R₁)) : z ≤ R₁ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hzO.2 x hx
  have hbR : Desingularization.LogRegularModels.IsUnitIn R₁ b := by
    apply isUnitIn_of_dominates_residueImage ρ hres hR₁ξ hR₁loc hdom (hOR hb)
    have h1 := isUnitIn_residueImage ρ hres hzξ hbu
    exact ⟨hz'R (hz'z h1.1), h1.2.1, hz'R (hz'z h1.2.2)⟩
  rw [div_eq_mul_inv]
  exact R₁.mul_mem (hOR ha) hbR.2.2

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
