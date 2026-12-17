import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SaturatingUnits
section
universe u

section
variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_mul {R : Subalgebra kb Kb} {x y : Kb} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_one (R : Subalgebra kb Kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R 1 :=
  ⟨one_mem R, one_ne_zero, by rw [inv_one]; exact one_mem R⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff {R : Subalgebra kb Kb} {x y : Kb} : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} ↔ ∃ r ∈ R, y = r * x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mul_mem_spanIn_singleton {R : Subalgebra kb Kb} {x y c : Kb} (hc : c ∈ R) (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x}) :
    c * y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} := by
  obtain ⟨r, hr, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.1 hy
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.2 ⟨c * r, mul_mem hc hr, by ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_singleton_prime_of_isPrime {R : Subalgebra kb Kb} {x : Kb} (hxR : x ∈ R) (hP : (Ideal.span {(⟨x, hxR⟩ : R)}).IsPrime) :
    (∀ a ∈ R, ∀ b ∈ R, a * b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} → a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} ∨ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x}) ∧ (1 : Kb) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} := by
  have key : ∀ y (hy : y ∈ R), y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} ↔ (⟨y, hy⟩ : R) ∈ Ideal.span {(⟨x, hxR⟩ : R)} := by
    intro y hy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr⟩, rfl⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, c.2, congrArg Subtype.val hc.symm⟩
  refine ⟨fun a ha b hb hab => ?_, fun h1 => ?_⟩
  · rw [key _ (mul_mem ha hb)] at hab
    rw [key a ha, key b hb]
    exact hP.mem_or_mem (by simpa using hab)
  · rw [key 1 (one_mem R)] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by convert h1 using 1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.span_singleton_isPrime_of_saturated {A Af R : Subalgebra kb Kb} (hAAf : A ≤ Af) (hAfR : Af ≤ R)
    (hform : ∀ a ∈ Af, ∃ a₀ ∈ A, ∃ e ∈ A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Af e ∧ a = a₀ / e) {x : Kb} (hx : x ∈ A) {s₀ : Kb} (hs₀0 : s₀ ≠ 0)
    (hs₀i : s₀⁻¹ ∈ Af) (hsat : ∀ a ∈ A, a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} → s₀ * a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A {x})
    (hprime : ∀ a ∈ R, ∀ b ∈ R, a * b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} → a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} ∨ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x})
    (hne : (1 : Kb) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x}) : (Ideal.span {(⟨x, hAAf hx⟩ : Af)}).IsPrime := by
  have memI : ∀ y : Af, y ∈ Ideal.span {(⟨x, hAAf hx⟩ : Af)} ↔ ∃ c ∈ Af, (y : Kb) = c * x := by
    intro y
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, c.2, rfl⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨⟨c, hc⟩, Subtype.ext h.symm⟩
  have toR : ∀ y : Af, y ∈ Ideal.span {(⟨x, hAAf hx⟩ : Af)} → (y : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} := by
    intro y hy
    obtain ⟨c, hc, h⟩ := (memI y).1 hy
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.2 ⟨c, hAfR hc, h⟩
  have back : ∀ a : Af, (a : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} → a ∈ Ideal.span {(⟨x, hAAf hx⟩ : Af)} := by
    intro a ha
    obtain ⟨a₀, ha₀, e, he, heU, hae⟩ := hform a a.2
    have he0 : e ≠ 0 := heU.2.1
    have ha₀eq : a₀ = (a : Kb) * e := by rw [hae]; field_simp
    have ha₀R : a₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} := by
      rw [ha₀eq, mul_comm]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mul_mem_spanIn_singleton (hAfR (hAAf he)) ha
    obtain ⟨d, hd, hdx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.1 (hsat a₀ ha₀ ha₀R)
    refine (memI a).2 ⟨s₀⁻¹ * d * e⁻¹, mul_mem (mul_mem hs₀i (hAAf hd)) heU.2.2, ?_⟩
    rw [hae]
    have : a₀ = s₀⁻¹ * (s₀ * a₀) := by field_simp
    rw [this, hdx]
    field_simp
  refine ⟨fun htop => hne ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : Af) ∈ Ideal.span {(⟨x, hAAf hx⟩ : Af)} := by rw [htop]; trivial
    simpa using toR 1 h1
  · have hab' := toR _ hab
    rw [Subalgebra.coe_mul] at hab'
    rcases hprime _ (hAfR a.2) _ (hAfR b.2) hab' with h | h
    · exact Or.inl (back a h)
    · exact Or.inr (back b h)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.span_pair_isPrime_of_ker {S A : Type u} [CommRing S] [CommRing A] (σ : S →+* A) (hσ : Function.Surjective σ) (q t : S)
    (hker : RingHom.ker σ = Ideal.span {q}) (hP : (Ideal.span {σ t}).IsPrime) : (Ideal.span {q, t}).IsPrime := by
  have heq : Ideal.span {q, t} = (Ideal.span {σ t}).comap σ := by
    have h1 : Ideal.span {σ t} = (Ideal.span {t}).map σ := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [h1, Ideal.comap_map_of_surjective' σ hσ, hker, sup_comm, Ideal.span_insert]
  rw [heq]
  exact Ideal.comap_isPrime σ _

section
variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.exists_saturating_unit (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) {A R : Subalgebra kb Kb} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) {x : Kb} :
    ∃ s₀ ∈ A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R s₀ ∧ ∀ a ∈ A, a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} → s₀ * a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A {x} := by
  classical
  have hN := (hB.chart hA).1
  have hLoc := (hB.spec_iff.1 hR).2
  obtain ⟨T, hTS, hTf, hspan⟩ :=
    hB.fin_span (A := A) (S := {a | a ∈ A ∧ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x}}) hN (fun a ha => ha.1)
  have key : ∀ g ∈ T, ∃ b ∈ A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R b ∧ b * g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A {x} := by
    intro g hg
    obtain ⟨r, hr, hgr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.1 (hTS hg).2
    obtain ⟨a, ha, b, hb, hbU, hrab⟩ := hLoc.2 r hr
    refine ⟨b, hb, hbU, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.2 ⟨a, ha, ?_⟩⟩
    have hb0 : b ≠ 0 := hbU.2.1
    rw [hgr, hrab]
    field_simp
  choose! bf hbA hbU hbg using key
  refine ⟨∏ g ∈ hTf.toFinset, bf g, prod_mem (fun g hg => hbA g (hTf.mem_toFinset.1 hg)), ?_, ?_⟩
  · exact Finset.prod_induction bf (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R) (fun _ _ h1 h2 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_mul h1 h2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_one R)
      (fun g hg => hbU g (hTf.mem_toFinset.1 hg))
  · intro a ha haR
    have haS : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A T := by
      rw [hspan]
      exact Submodule.subset_span ⟨ha, haR⟩
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at haS
    rw [SetLike.mem_coe] at haS
    clear ha haR
    induction haS using Submodule.span_induction with
    | mem g hg =>
      have hg' : g ∈ hTf.toFinset := hTf.mem_toFinset.2 hg
      rw [← Finset.mul_prod_erase _ _ hg']
      have : bf g * (∏ g' ∈ hTf.toFinset.erase g, bf g') * g =
          (∏ g' ∈ hTf.toFinset.erase g, bf g') * (bf g * g) := by ring
      rw [this]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mul_mem_spanIn_singleton
        (prod_mem (fun g' hg'' => hbA g' (hTf.mem_toFinset.1 (Finset.mem_of_mem_erase hg''))))
        (hbg g hg)
    | zero =>
      rw [mul_zero]
      exact (Submodule.span A {x}).zero_mem
    | add y w _ _ hy hw =>
      rw [mul_add]
      exact (Submodule.span A {x}).add_mem hy hw
    | smul c y _ hy =>
      have : (∏ g ∈ hTf.toFinset, bf g) * (c • y) = (c : Kb) * ((∏ g ∈ hTf.toFinset, bf g) * y) := by
        rw [Subalgebra.smul_def]
        ring
      rw [this]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mul_mem_spanIn_singleton c.2 hy

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SaturatingUnits
