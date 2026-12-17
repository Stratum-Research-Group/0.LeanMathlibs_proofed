import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Mathlib.RingTheory.MvPowerSeries.Inverse
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
open AlgebraicGeometry MvPowerSeries IsLocalRing

universe u

section

variable {K : Type*} [Field K] {σ : Type*}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff (l : σ) (f : MvPowerSeries σ K) : K := coeff (Finsupp.single l 1) f

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_add (l : σ) (f g : MvPowerSeries σ K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (f + g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l f + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l g := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_mul (l : σ) (f g : MvPowerSeries σ K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (f * g) = constantCoeff f * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l g + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l f * constantCoeff g := by
  classical
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff, coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.mem_maximalIdeal_iff_constantCoeff (f : MvPowerSeries σ K) :
    f ∈ maximalIdeal (MvPowerSeries σ K) ↔ constantCoeff f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    not_not]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_of_mem_sq (l : σ) {x : MvPowerSeries σ K} (hx : x ∈ maximalIdeal (MvPowerSeries σ K) ^ 2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l x = 0 := by
  rw [sq] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_mul, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.mem_maximalIdeal_iff_constantCoeff a).1 ha, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.mem_maximalIdeal_iff_constantCoeff b).1 hb]
    simp
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_add, hx, hy, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearIndependent_cotangent_of_linearCoeff {ι : Type*} [Fintype ι] (f : ι → MvPowerSeries σ K)
    (h0 : ∀ i, constantCoeff (f i) = 0)
    (hl : LinearIndependent K (fun i (l : σ) => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (f i))) :
    LinearIndependent (ResidueField (MvPowerSeries σ K)) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  choose s hs using fun i => residue_surjective (r i)
  have hmem : ∀ i, f i ∈ maximalIdeal (MvPowerSeries σ K) := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.mem_maximalIdeal_iff_constantCoeff _).2 (h0 i)
  let y : maximalIdeal (MvPowerSeries σ K) :=
    ∑ i, s i • (⟨f i, hmem i⟩ : maximalIdeal (MvPowerSeries σ K))
  have hy : (maximalIdeal (MvPowerSeries σ K)).toCotangent y = 0 := by
    rw [← hr]
    simp only [y, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem (hmem i), ← hs i, ← ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at hy
  have hyc : (y : MvPowerSeries σ K) = ∑ i, s i * f i := by
    simp [y, smul_eq_mul]
  have hlin : ∀ l, ∑ i, constantCoeff (s i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (f i) = 0 := by
    intro l
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_of_mem_sq l hy
    rw [hyc] at h
    rw [← h]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_mul l (s i) (f i)
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff] at this
    rw [this, h0 i, mul_zero, add_zero]
  have hc := Fintype.linearIndependent_iff.1 hl (fun i => constantCoeff (s i)) (by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hlin l)
  rw [← hs i]
  exact (residue_eq_zero_iff _).2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.mem_maximalIdeal_iff_constantCoeff _).2 (hc i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.PowerSeriesEndpoint (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) {c : ℕ} (e : Fin c → V.presheaf.stalk x) :
    Prop :=
  ∃ (K : Type u) (_ : Field K) (n : ℕ) (ψ : V.presheaf.stalk x →+* MvPowerSeries (Fin n) K), IsLocalHom ψ ∧
    (∀ m, x ∈ B m → ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x m a → ψ a = 0) ∧ (∀ i, constantCoeff (ψ (e i)) = 0) ∧
    LinearIndependent K (fun i (l : Fin n) => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (ψ (e i)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.endData_of_powerSeriesEndpoint {V : Scheme.{u}} {ι : Type} {B : ι → Set V} {x : V} {c : ℕ}
    {e : Fin c → V.presheaf.stalk x}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.PowerSeriesEndpoint V B x e) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.HasIndependentCotangentImages V B x e := by
  obtain ⟨K, _, n, ψ, hψ, hk, h0, hl⟩ := h
  exact ⟨MvPowerSeries (Fin n) K, inferInstance, inferInstance, ψ, hψ, hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearIndependent_cotangent_of_linearCoeff _ h0 hl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
