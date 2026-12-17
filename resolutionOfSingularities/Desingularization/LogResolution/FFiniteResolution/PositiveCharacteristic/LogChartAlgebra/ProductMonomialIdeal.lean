import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ToricDesingularization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn_singleton_mul {R : Subalgebra k K} {m m' f g : K} (hf : f ∈ spanIn R {m}) (hg : g ∈ spanIn R {m'}) :
    f * g ∈ spanIn R {m * m'} := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton] at hf hg ⊢
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  refine ⟨a * b, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
  ring

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ⟨(hm.2.2 hf).1, ?_⟩⟩
  obtain ⟨n, hn⟩ := (hm.2.2 hf).2
  obtain ⟨n', hn'⟩ := (hm'.2.2 hf).2
  refine ⟨n + n', ?_⟩
  rw [pow_add]
  exact mul_mem_spanIn_singleton_mul hn hn'

theorem mulIdeal_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold mulIdeal spanIn
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem coe_span_spanIn (R : Subalgebra k K) (S : Set K) :
    ((Submodule.span R (spanIn R S) : Submodule R K) : Set K) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem isMonomialIdeal_mulIdeal {π I J : IdealSheaf k K} {R : Subalgebra k K} (hI : IsMonomialIdeal π I R) (hJ : IsMonomialIdeal π J R) :
    IsMonomialIdeal π (mulIdeal I J) R := by
  unfold IsMonomialIdeal
  apply Set.Subset.antisymm
  · intro f hf
    rw [mulIdeal_eq_span_mul] at hf
    have hle : Submodule.span R (I R) * Submodule.span R (J R) ≤
        Submodule.span R (mulIdeal I J R ∩ monomials π R) := by
      rw [Submodule.span_mul_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ spanIn R (I R ∩ monomials π R) := by rw [← hI]; exact ha
      have hb' : b ∈ spanIn R (J R ∩ monomials π R) := by rw [← hJ]; exact hb
      have hmul : Submodule.span R (I R ∩ monomials π R) * Submodule.span R (J R ∩ monomials π R) ≤
          Submodule.span R (mulIdeal I J R ∩ monomials π R) := by
        rw [Submodule.span_mul_span]
        apply Submodule.span_mono
        rintro _ ⟨a₀, ha₀, b₀, hb₀, rfl⟩
        exact ⟨Submodule.subset_span ⟨a₀, ha₀.1, b₀, hb₀.1, rfl⟩, mul_mem_monomials ha₀.2 hb₀.2⟩
      exact hmul (Submodule.mul_mem_mul ha' hb')
    exact hle hf
  · unfold spanIn
    intro f hf
    have : Submodule.span R (mulIdeal I J R ∩ monomials π R) ≤ Submodule.span R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} :=
      Submodule.span_le.mpr (fun x hx => hx.1)
    exact this hf

theorem mulIdeal_eq_spanIn_mul {I J : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (hI : I R = spanIn R {a}) (hJ : J R = spanIn R {b}) :
    mulIdeal I J R = spanIn R {a * b} := by
  rw [mulIdeal_eq_span_mul, hI, hJ]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_eq, Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem eq_zero_of_mem_spanIn_zero {R : Subalgebra k K} {x : K} (h : x ∈ spanIn R {(0:K)}) : x = 0 := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton, smul_zero] at h
  obtain ⟨_, rfl⟩ := h
  rfl

theorem exists_eq_spanIn_singleton_of_span_mul_eq (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {I J : Set K}
    (hI : ((Submodule.span R I : Submodule R K) : Set K) = I) (hJ : ((Submodule.span R J : Submodule R K) : Set K) = J)
    {g : K} (hg : g ≠ 0) (h : ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) = spanIn R {g}) :
    (∃ a, a ≠ 0 ∧ I = spanIn R {a}) ∧ (∃ b, b ≠ 0 ∧ J = spanIn R {b}) := by
  have h' : Submodule.span R I * Submodule.span R J = Submodule.span R {g} := SetLike.coe_injective h
  obtain ⟨a, ha, hae⟩ := hB.princ_factor hR hg h'
  obtain ⟨b, hb, hbe⟩ := hB.princ_factor hR hg (by rw [mul_comm]; exact h')
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · rw [← hI, hae]; rfl
  · rw [← hJ, hbe]; rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
