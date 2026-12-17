import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.DistanceViaDerivation
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

theorem isPBasis_empty_of_perfect (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (Fin.elim0 : Fin 0 → k) := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have : PerfectRing k p := PerfectField.toPerfectRing p
  intro f
  refine ⟨fun _ => (frobeniusEquiv k p).symm f, ?_, fun a ha => ?_⟩
  · simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.univ_unique,
      Finset.sum_singleton]
    exact ((frobeniusEquiv k p).apply_symm_apply f).symm
  · funext I
    have ha : f = ∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (Fin.elim0 : Fin 0 → k) J * a J ^ p := ha
    rw [Finset.sum_eq_single I (fun J _ hJ => absurd (Subsingleton.elim J I) hJ)
      (fun h => absurd (Finset.mem_univ I) h)] at ha
    simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at ha
    apply (frobeniusEquiv k p).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def]
    exact ha.symm

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem exists_taylorMap_of_isPBasis {p : ℕ} [Fact p.Prime] [CharP k p] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (τ : Fin n → K) (hτ : IsPBasis τ) :
    ∃ T : K →ₐ[k] MvPowerSeries (Fin n) K, (∀ g, MvPowerSeries.constantCoeff (T g) = g) ∧
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) := by
  classical
  have hK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hq : ringExpChar K = p := ringExpChar.eq K p
  have hτ' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ := by
    subst hq
    exact hτ
  obtain ⟨T, ⟨hT1, hT0⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (p := p) K τ hτ'
  have hC : CharP (MvPowerSeries (Fin n) K) p :=
    charP_of_injective_algebraMap (R := K) (MvPowerSeries.C_injective (σ := Fin n) (R := K)) p
  let J : ℕ → Ideal (MvPowerSeries (Fin n) K) := fun j => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.orderGeIdeal (Fin n) K (p ^ j)
  have hmem : ∀ j f, f ∈ J j ↔ ((p ^ j : ℕ) : ℕ∞) ≤ f.order := fun _ _ => Iff.rfl
  have hp : p.Prime := Fact.out
  have hJp : ∀ j, ∀ x ∈ J j, x ^ p ∈ J (j+1) := by
    intro j x hx; rw [hmem] at hx ⊢
    refine le_trans ?_ (MvPowerSeries.le_order_pow p)
    calc ((p ^ (j+1) : ℕ) : ℕ∞) = p • ((p ^ j : ℕ) : ℕ∞) := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ p • x.order := nsmul_le_nsmul_right hx p
  have haus : ∀ x, (∀ j, x ∈ J j) → x = 0 := by
    intro x hx
    rw [← MvPowerSeries.order_eq_top_iff]
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := hx m
    rw [hmem, ← hm] at h1
    have : m < p ^ m := Nat.lt_pow_self hp.one_lt
    exact absurd (by exact_mod_cast h1) (not_le.mpr this)
  have hperf : PerfectField k := Desingularization.PerfectBaseField.instPerfectFieldOfPerfectBaseField k
  have hlin : T.comp (algebraMap k K) = algebraMap k (MvPowerSeries (Fin n) K) := by
    refine Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHom_eq_of_filtration (p := p) (isPBasis_empty_of_perfect k p) J hJp haus _ _
      (fun i => Fin.elim0 i) (fun x => ?_)
    have hJ0 : ∀ f, f ∈ J 0 ↔ MvPowerSeries.constantCoeff f = 0 := by
      intro f; rw [hmem]; simpa using MvPowerSeries.one_le_order_iff_constCoeff_eq_zero
    rw [hJ0, map_sub, RingHom.comp_apply, hT0, sub_eq_zero, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.constantCoeff_C]
  refine ⟨{ T with commutes' := fun c => congrArg (fun f => f c) hlin }, hT0, fun i => ?_⟩
  show T (τ i) = _
  rw [hT1 i]
  rfl

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor
