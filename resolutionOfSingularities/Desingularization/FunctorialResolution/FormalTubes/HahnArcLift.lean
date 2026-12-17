import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.FormalTubes.ArcLifting.HeightOnePrimes
import Desingularization.FunctorialResolution.FormalTubes.ArcLifting.CurvePoints
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open Desingularization.FunctorialResolution.FormalTubes.ArcLifting TensorProduct

theorem exists_hahnArc_lift : HahnArcLiftExists.{u} := by
  intro k P _ _ _ T hfin hT κ _ _ hκ z hz
  haveI : Algebra.FiniteType κ (κ ⊗[k] P) := Algebra.FiniteType.baseChange κ
  haveI : IsNoetherianRing (κ ⊗[k] P) := Algebra.FiniteType.isNoetherianRing κ (κ ⊗[k] P)
  let zQ : κ ⊗[k] P →ₐ[κ] κ :=
    Algebra.TensorProduct.lift (AlgHom.id κ κ) z (fun _ _ => Commute.all _ _)
  have hzQ_left : ∀ c : κ, zQ (c ⊗ₜ[k] (1 : P)) = c := fun c => by simp [zQ]
  have hzQ_right : ∀ a : P, zQ ((1 : κ) ⊗ₜ[k] a) = z a := fun a => by simp [zQ]
  have hzQ_surj : Function.Surjective zQ := fun c => ⟨c ⊗ₜ[k] (1 : P), hzQ_left c⟩
  let M : Ideal (κ ⊗[k] P) := RingHom.ker zQ
  haveI hMmax : M.IsMaximal := RingHom.ker_isMaximal_of_surjective zQ hzQ_surj
  have hres : ∀ q : κ ⊗[k] P, q - algebraMap κ (κ ⊗[k] P) (zQ q) ∈ M := by
    intro q
    simp only [M, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  have hT'M : ((1 : κ) ⊗ₜ[k] T) ∈ M := by
    simp only [M, RingHom.mem_ker]
    rw [hzQ_right, hz]
  have hinj : Function.Injective (LinearMap.mulRight k T) := by
    intro a b hab
    simp only [LinearMap.mulRight_apply] at hab
    have h := (mem_nonZeroDivisors_iff_right.mp hT) (a - b) (by rw [sub_mul, hab, sub_self])
    exact sub_eq_zero.mp h
  have key : ∀ x : κ ⊗[k] P,
      x * ((1 : κ) ⊗ₜ[k] T) = (LinearMap.lTensor κ (LinearMap.mulRight k T)) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c a => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [add_mul, hx, hy, map_add]
  have hT'nzd : ((1 : κ) ⊗ₜ[k] T) ∈ nonZeroDivisors (κ ⊗[k] P) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := κ) _ hinj
    rw [← key, hx, map_zero]
  obtain ⟨p, hp, hpM, hTp, hht⟩ := exists_prime_height_le_one_not_mem M _ hT'M hT'nzd
  haveI := hp
  have hsurj : Function.Surjective (Ideal.Quotient.mk p) := Ideal.Quotient.mk_surjective
  haveI hM'max : (M.map (Ideal.Quotient.mk p)).IsMaximal := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective _ hsurj hMmax with h | h
    · exfalso
      have h1 : (1 : κ ⊗[k] P ⧸ p) ∈ M.map (Ideal.Quotient.mk p) := h ▸ Submodule.mem_top
      obtain ⟨x, hxM, hx1⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1
      have hx : x - 1 ∈ p := by
        rw [← Ideal.Quotient.eq, hx1, map_one]
      have h1M : (1 : κ ⊗[k] P) ∈ M := by
        have := M.sub_mem hxM (hpM hx)
        simpa using this
      exact hMmax.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
    · exact h
  have hκD : ∀ d : κ ⊗[k] P ⧸ p, ∃ c : κ,
      d - algebraMap κ (κ ⊗[k] P ⧸ p) c ∈ M.map (Ideal.Quotient.mk p) := by
    intro d
    obtain ⟨q, rfl⟩ := hsurj d
    refine ⟨zQ q, ?_⟩
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk p) (hres q)
    rw [map_sub, Ideal.Quotient.mk_algebraMap] at this
    exact this
  have hT0 : Ideal.Quotient.mk p ((1 : κ) ⊗ₜ[k] T) ≠ 0 := fun h =>
    hTp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hTD : Ideal.Quotient.mk p ((1 : κ) ⊗ₜ[k] T) ∈ M.map (Ideal.Quotient.mk p) :=
    Ideal.mem_map_of_mem _ hT'M
  obtain ⟨φ, hφT, hφn, hφr⟩ :=
    exists_hahnArc_of_curve_point (κ := κ) (D := κ ⊗[k] P ⧸ p) _ hht hκD _ hT0 hTD
  have hsc : ∀ r : k,
      algebraMap k (HahnRing κ) r = algebraMap κ (HahnRing κ) (algebraMap k κ r) := by
    intro r
    unfold HahnRing
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
      IsScalarTower.algebraMap_apply k κ (PowerSeries κ) r]
  let ψ : P →ₐ[k] HahnRing κ :=
    { toRingHom := (φ.toRingHom.comp (Ideal.Quotient.mk p)).comp
        (Algebra.TensorProduct.includeRight : P →ₐ[k] κ ⊗[k] P).toRingHom
      commutes' := fun r => by
        change φ (Ideal.Quotient.mk p (Algebra.TensorProduct.includeRight (algebraMap k P r))) = _
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k κ (κ ⊗[k] P),
          Ideal.Quotient.mk_algebraMap, AlgHom.commutes, hsc] }
  have hψ : ∀ a : P, ψ a = φ (Ideal.Quotient.mk p ((1 : κ) ⊗ₜ[k] a)) := fun a => rfl
  refine ⟨⟨ψ, by rw [hψ]; exact hφT, by rw [hψ]; exact hφn⟩, ?_⟩
  intro a
  change residue (ψ a) = z a
  rw [hψ]
  apply hφr
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk p) (hres ((1 : κ) ⊗ₜ[k] a))
  rw [hzQ_right, map_sub, Ideal.Quotient.mk_algebraMap] at this
  exact this

end Desingularization.FunctorialResolution.FormalTubes
