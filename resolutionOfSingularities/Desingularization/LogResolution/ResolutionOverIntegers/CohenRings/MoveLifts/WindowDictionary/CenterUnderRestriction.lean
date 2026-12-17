import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProductPullbackNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace LiftNormAndSncPrincipalTransfer

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]
  {m : ℕ} {t : Fin m → Λ}

def extendIdealSheaf (ι : KV →ₐ[Λ] Kh) (V : PointSpace Λ KV) (I : IdealSheaf Λ KV) : IdealSheaf Λ Kh :=
  fun R => spanIn R (ι '' (pullback V I (R.comap ι) : Set KV))

theorem untiltFieldNorm_cast {a b : WittVector p O} (h : a = b) (z : UntiltField Vp b) :
    untiltFieldNorm Vp a (cast (congrArg (UntiltField Vp) h.symm) z) = untiltFieldNorm Vp b z := by
  subst h
  rfl

theorem seminorm_apply_of_isRestriction {ι : KV →ₐ[Λ] Kh} {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ Kh t} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t}
    (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) (f : KV) :
    P.seminorm f = P'.seminorm (ι f) := by
  obtain ⟨h, hR, hη⟩ := hr
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  by_cases hf : f ∈ P.R
  · have hf' : ι f ∈ P'.R := by rw [hR] at hf; exact hf
    rw [dif_pos hf, dif_pos hf', hη f hf hf', untiltFieldNorm_cast h]
  · have hf' : ι f ∉ P'.R := by rw [hR] at hf; exact hf
    rw [dif_neg hf, dif_neg hf']

theorem isUnitIn_comap_iff (ι : KV →ₐ[Λ] Kh) (R : Subalgebra Λ Kh) (f : KV) :
    IsUnitIn (R.comap ι) f ↔ IsUnitIn R (ι f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem isCenter_comap_of_isRestriction {ι : KV →ₐ[Λ] Kh} {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ Kh t} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t}
    (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P)
    {R : Subalgebra Λ Kh} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P (R.comap ι) := by
  have hR := hr.2.1
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · rw [hR]; exact hc.1 hx
  · rw [seminorm_apply_of_isRestriction hr f, isUnitIn_comap_iff]
    exact hc.2 (ι f) hf

theorem isCenter_of_dominates {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t} {R R₀ : Subalgebra Λ KV}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (d : Dominates R R₀) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := by
  refine ⟨d.1.trans c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  refine ⟨fun h h0 => h ⟨d.1 h0.1, h0.2.1, d.1 h0.2.2⟩, fun h h0 => (d.2 ⟨hf, h⟩).2 ?_⟩
  exact h0

theorem dominates_comap {ι : KV →ₐ[Λ] Kh} {R : Subalgebra Λ Kh} {R₀ : Subalgebra Λ KV}
    (h1 : ∀ x ∈ R₀, ι x ∈ R) (h2 : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) : Dominates (R.comap ι) R₀ := by
  refine ⟨fun x hx => h1 x hx, fun x hx => ?_⟩
  have := h2 x hx
  exact ⟨this.1, fun hu => this.2 ((isUnitIn_comap_iff ι R x).1 hu)⟩

end LiftNormAndSncPrincipalTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
