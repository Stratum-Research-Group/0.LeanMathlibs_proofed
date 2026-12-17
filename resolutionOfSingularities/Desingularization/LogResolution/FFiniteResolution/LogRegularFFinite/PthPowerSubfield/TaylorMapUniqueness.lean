import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.AdditiveLawExpansion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
open MvPowerSeries Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

namespace TaylorMapLogCoordinates

universe u

section
variable {K : Type u} [Field K]

theorem ringHom_ext_of_isPBasis {σ : Type*} (p : ℕ) [hp : Fact p.Prime] [CharP K p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t)
    (φ ψ : K →+* MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (φ f) = constantCoeff (ψ f))
    (ht' : ∀ i, φ (t i) = ψ (t i)) : φ = ψ := by
  have : CharP (MvPowerSeries σ K) p := charP_of_injective_ringHom (C_injective (σ := σ) (R := K)) p
  have key : ∀ n : ℕ, ∀ f : K, ∀ d : σ →₀ ℕ, d.degree < n + 1 → coeff d (φ f - ψ f) = 0 := by
    intro n
    induction n with
    | zero =>
      intro f d hd
      have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst this
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
    | succ n ih =>
      intro f d hd
      obtain ⟨a, ha, -⟩ := ht f
      have hexp : φ f - ψ f = ∑ I, (∏ i, ψ (t i) ^ (I i : ℕ)) * (φ (a I) - ψ (a I)) ^ p := by
        conv_lhs => rw [ha]
        simp only [map_sum, map_mul, map_prod, map_pow, ht']
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [hexp, map_sum]
      refine Finset.sum_eq_zero fun I _ => ?_
      refine Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.AdditiveFormalGroupLaw.coeff_mul_pow_eq_zero _ _ p (n + 1) (fun d' hd' => ih (a I) d' hd') d ?_
      have := hp.out.two_le
      nlinarith
  ext f d
  have := key d.degree f d (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem constantCoeff_rescale {σ : Type*} (a : σ → K) (F : MvPowerSeries σ K) :
    constantCoeff (rescale a F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, ← coeff_zero_eq_constantCoeff_apply]; simp

theorem rescale_C {σ : Type*} (a : σ → K) (c : K) : rescale a (C c) = C c := by
  classical
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_X {σ : Type*} (a : σ → K) (s : σ) : rescale a (X s) = C (a s) * X s := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem exists_taylorMap_logCoordinates (p : ℕ) [Fact p.Prime] [CharP K p] (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} p) {r c d : ℕ}
    (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) :
    ∃ τ : K →+* MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, (∀ f, constantCoeff (τ f) = f) ∧
      (∀ i, τ (e i) = C (e i : K) * (1 + C (1 : K) * X (Sum.inl i))) ∧
      (∀ i, τ (y i) = C (y i) + C (1 : K) * X (Sum.inr (Sum.inl i))) ∧
      (∀ i, τ (W i) = C (W i) + C (1 : K) * X (Sum.inr (Sum.inr i))) := by
  obtain ⟨T0, ⟨hT0, hc0⟩, -⟩ := hT K (logCoordinates e y W) hpb
  let a : Fin r ⊕ Fin c ⊕ Fin d → K := Sum.elim (fun i => (e i : K)) (fun _ => 1)
  refine ⟨(rescale a).comp T0, fun f => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [RingHom.comp_apply, constantCoeff_rescale, hc0]
  · have h := hT0 (Sum.inl i)
    simp only [RingHom.comp_apply]
    change rescale a (T0 (logCoordinates e y W (Sum.inl i))) = _
    rw [h, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add, rescale_C, rescale_X]
    simp [a, logCoordinates, mul_add]
  · have h := hT0 (Sum.inr (Sum.inl i))
    simp only [RingHom.comp_apply]
    change rescale a (T0 (logCoordinates e y W (Sum.inr (Sum.inl i)))) = _
    rw [h, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add, rescale_C, rescale_X]
    simp [a, logCoordinates]
  · have h := hT0 (Sum.inr (Sum.inr i))
    simp only [RingHom.comp_apply]
    change rescale a (T0 (logCoordinates e y W (Sum.inr (Sum.inr i)))) = _
    rw [h, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add, rescale_C, rescale_X]
    simp [a, logCoordinates]

theorem rescale_const_comp_taylorMap {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (T : K)
    (τ : K →+* MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (he : ∀ i, τ (e i) = C (e i : K) * (1 + C (1 : K) * X (Sum.inl i)))
    (hy : ∀ i, τ (y i) = C (y i) + C (1 : K) * X (Sum.inr (Sum.inl i)))
    (hW : ∀ i, τ (W i) = C (W i) + C (1 : K) * X (Sum.inr (Sum.inr i))) :
    (∀ f, constantCoeff (((rescale (fun _ => T)).comp τ) f) = f) ∧
      (∀ i, ((rescale (fun _ => T)).comp τ) (e i) = C (e i : K) * (1 + C T * X (Sum.inl i))) ∧
      (∀ i, ((rescale (fun _ => T)).comp τ) (y i) = C (y i) + C T * X (Sum.inr (Sum.inl i))) ∧
      (∀ i, ((rescale (fun _ => T)).comp τ) (W i) = C (W i) + C T * X (Sum.inr (Sum.inr i))) ∧
      ∀ f n, coeff n (((rescale (fun _ => T)).comp τ) f) = (n.prod fun _ m => T ^ m) * coeff n (τ f) := by
  refine ⟨fun f => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun f n => ?_⟩
  · simp only [RingHom.comp_apply, constantCoeff_rescale, h0]
  · simp only [RingHom.comp_apply, he, map_mul, map_add, map_one, rescale_C, rescale_X]; simp
  · simp only [RingHom.comp_apply, hy, map_mul, map_add, rescale_C, rescale_X]; simp
  · simp only [RingHom.comp_apply, hW, map_mul, map_add, rescale_C, rescale_X]; simp
  · simp only [RingHom.comp_apply, coeff_rescale]

theorem prod_pow_mem {k : Type u} [Field k] [Algebra k K] (A : Subalgebra k K) {σ : Type*} (T : K) (hT : T ∈ A)
    (n : σ →₀ ℕ) : (n.prod fun _ m => T ^ m) ∈ A :=
  Subalgebra.prod_mem A fun _ _ => A.pow_mem hT _

noncomputable def toPrimeSubfieldAlgHom (k : Type u) [Field k] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p] {σ : Type}
    (f : K →+* MvPowerSeries σ K) : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries σ K :=
  { f with
    commutes' := fun c => by
      obtain ⟨n, hn⟩ := Desingularization.LogResolution.exists_natCast_eq_of_mem_primeSubfield k p c
      have h1 : algebraMap (Desingularization.LogResolution.primeSubfield k) K c = (n : K) := by
        have : algebraMap (Desingularization.LogResolution.primeSubfield k) K c = algebraMap k K (c : k) := rfl
        rw [this, hn, map_natCast]
      change f (algebraMap (Desingularization.LogResolution.primeSubfield k) K c) = algebraMap (Desingularization.LogResolution.primeSubfield k) (MvPowerSeries σ K) c
      rw [MvPowerSeries.algebraMap_apply, h1, map_natCast, map_natCast] }

theorem toPrimeSubfieldAlgHom_apply (k : Type u) [Field k] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p] {σ : Type}
    (f : K →+* MvPowerSeries σ K) (x : K) : toPrimeSubfieldAlgHom k p f x = f x := rfl

end

end TaylorMapLogCoordinates

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorMapLogCoordinates

universe u

theorem algHom_eq_of_eq_on_logCoordinates {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (logCoordinates e y W))
    {σ : Type} (τ τ' : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (h0' : ∀ f, constantCoeff (τ' f) = f) (he : ∀ i, τ (e i) = τ' (e i)) (hy : ∀ i, τ (y i) = τ' (y i))
    (hW : ∀ i, τ (W i) = τ' (W i)) : τ = τ' := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rw [ringExpChar.eq K p] at hpb
  have := ringHom_ext_of_isPBasis p (logCoordinates e y W) hpb τ.toRingHom τ'.toRingHom
    (fun f => (h0 f).trans (h0' f).symm) (by
      rintro (i | i | i)
      · exact he i
      · exact hy i
      · exact hW i)
  exact AlgHom.ext fun f => congrArg (fun φ : K →+* MvPowerSeries σ K => φ f) this

theorem logChartRingTaylorExistsUnique_of_existsUniqueTaylorMap (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} p) : LogChartRingTaylorExistsUnique k := by
  intro K _ _ π A r c d e Q y W a₀ hch
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hA := logChartRingPBasisTaylorIntegral_of_frobeniusFinite k p K π A r c d e Q y W a₀ hch
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W) := by rw [← ringExpChar.eq K p]; exact hA.1
  refine ⟨fun T => ?_, fun τ τ' h0 h0' he hy hW => algHom_eq_of_eq_on_logCoordinates p e y W hA.1 τ τ' h0 h0' he hy hW⟩
  obtain ⟨τ1, h0, he, hy, hW⟩ := exists_taylorMap_logCoordinates p hT e y W hpb
  obtain ⟨g0, ge, gy, gW, gc⟩ := rescale_const_comp_taylorMap e y W T τ1 h0 he hy hW
  refine ⟨Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p ((rescale (fun _ => T)).comp τ1), ⟨g0, ge, gy, gW⟩, fun hTA f hf n => ?_⟩
  change coeff n (((rescale (fun _ => T)).comp τ1) f) ∈ (A : Set K)
  rw [gc f n]
  have h1 := hA.2 (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1) ⟨h0, he, hy, hW⟩ f hf n
  exact A.mul_mem (prod_pow_mem A T hTA n) h1

theorem taylorMapExistsUnique_of_existsUniqueTaylorMap (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} p) : TaylorMapExistsUnique k := by
  intro K _ _ π R hpt C
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hA := (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p K π R hpt C).2
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates C.e C.y C.W) := by rw [← ringExpChar.eq K p]; exact hA.1
  refine ⟨fun T => ?_, fun τ τ' h0 h0' he hy hW => algHom_eq_of_eq_on_logCoordinates p C.e C.y C.W hA.1 τ τ' h0 h0' he hy hW⟩
  obtain ⟨τ1, h0, he, hy, hW⟩ := exists_taylorMap_logCoordinates p hT C.e C.y C.W hpb
  obtain ⟨g0, ge, gy, gW, gc⟩ := rescale_const_comp_taylorMap C.e C.y C.W T τ1 h0 he hy hW
  refine ⟨Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p ((rescale (fun _ => T)).comp τ1), g0, ⟨ge, gy, gW⟩, fun hTR f hf n => ?_⟩
  change coeff n (((rescale (fun _ => T)).comp τ1) f) ∈ (R : Set K)
  rw [gc f n]
  have h1 := hA.2 (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1) ⟨h0, he, hy, hW⟩ f hf n
  exact R.mul_mem (prod_pow_mem R T hTR n) h1

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
