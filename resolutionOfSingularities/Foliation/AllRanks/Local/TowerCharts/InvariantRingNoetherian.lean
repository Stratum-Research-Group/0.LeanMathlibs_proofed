import Foliation.AllRanks.Local.TowerCharts.InvariantRingLocalization
namespace Foliation.AllRanks.Local.TowerCharts end Foliation.AllRanks.Local.TowerCharts
namespace Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure end Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} {O₁ : Subalgebra k E}

def _root_.Foliation.AllRanks.Local.TowerCharts.integralClosureKtilSpan (C : RationalChart D) (O₁ : Subalgebra k E) (I : Ideal C.Sn) : Submodule (integralClosureKtil C O₁) E :=
  Submodule.span (integralClosureKtil C O₁) ((fun i : C.Sn => (i : E)) '' (I : Set C.Sn))

theorem _root_.Foliation.AllRanks.Local.TowerCharts.integralClosureKtil_smul_def (b : integralClosureKtil C O₁) (w : E) : b • w = (b : E) * w := rfl

variable [CharZero k] (h : IsLocalizedIntegralClosure n ρ D C O₁)
include h

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isRegularLocalRing_S : IsRegularLocalRing C.S := h.concl2.2.2.1.1

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_mul_mem_integralClosureKtilSpan_of_mem_map (I : Ideal C.Sn) (w : C.S)
    (hw : w ∈ Ideal.map (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom I) :
    ∃ β ∈ integralClosureKtil C O₁, β ∉ C.maximalIdealSet ∧ β * (w : E) ∈ integralClosureKtilSpan C O₁ I := by
  unfold Ideal.map at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨1, (integralClosureKtil C O₁).one_mem, fun hm => hm.2 isUnit_one, ?_⟩
    have e : (((Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom i : C.S) : E) = (i : E) := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion]
    rw [one_mul, e]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  | zero =>
    refine ⟨1, (integralClosureKtil C O₁).one_mem, fun hm => hm.2 isUnit_one, ?_⟩
    rw [ZeroMemClass.coe_zero, mul_zero]; exact (integralClosureKtilSpan C O₁ I).zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨β₁, hβ₁, hm₁, h₁⟩ := hx
    obtain ⟨β₂, hβ₂, hm₂, h₂⟩ := hy
    refine ⟨β₁ * β₂, mul_mem hβ₁ hβ₂,
      IsLocalizedIntegralClosure.mul_not_mem_maximalIdealSet h (IsLocalizedIntegralClosure.integralClosureKtil_le_R h hβ₁) (IsLocalizedIntegralClosure.integralClosureKtil_le_R h hβ₂) hm₁ hm₂, ?_⟩
    have e : β₁ * β₂ * ((x + y : C.S) : E) = (⟨β₂, hβ₂⟩ : integralClosureKtil C O₁) • (β₁ * (x : E)) +
        (⟨β₁, hβ₁⟩ : integralClosureKtil C O₁) • (β₂ * (y : E)) := by
      rw [integralClosureKtil_smul_def, integralClosureKtil_smul_def, Subalgebra.coe_add]; ring
    rw [e]
    exact (integralClosureKtilSpan C O₁ I).add_mem ((integralClosureKtilSpan C O₁ I).smul_mem _ h₁) ((integralClosureKtilSpan C O₁ I).smul_mem _ h₂)
  | smul a x _ hx =>
    obtain ⟨β, hβ, hm, h₁⟩ := hx
    obtain ⟨p, hp, q, hq, hqm, e⟩ := (IsLocalizedIntegralClosure.mem_S_iff_exists_div h).1 a.2
    have hq0 := IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet h hqm
    refine ⟨q * β, mul_mem hq hβ, IsLocalizedIntegralClosure.mul_not_mem_maximalIdealSet h (IsLocalizedIntegralClosure.integralClosureKtil_le_R h hq) (IsLocalizedIntegralClosure.integralClosureKtil_le_R h hβ) hqm hm, ?_⟩
    have e2 : q * β * ((a • x : C.S) : E) = (⟨p, hp⟩ : integralClosureKtil C O₁) • (β * (x : E)) := by
      rw [integralClosureKtil_smul_def, smul_eq_mul, Subalgebra.coe_mul, e]
      field_simp
    rw [e2]; exact (integralClosureKtilSpan C O₁ I).smul_mem _ h₁

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.tau_mem_integralClosureKtilSpan (I : Ideal C.Sn) {g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension} (hg : g ∈ kummerGaloisSubgroup C) {w : E} (hw : w ∈ integralClosureKtilSpan C O₁ I) :
    galoisLift C g w ∈ integralClosureKtilSpan C O₁ I := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [galoisLift_apply_of_mem_kummerGaloisSubgroup (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hg (mem_Sn.1 i.2).2.2]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  | zero => rw [map_zero]; exact (integralClosureKtilSpan C O₁ I).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (integralClosureKtilSpan C O₁ I).add_mem hx hy
  | smul a x _ hx =>
    rw [integralClosureKtil_smul_def, map_mul]
    exact (integralClosureKtilSpan C O₁ I).smul_mem (galoisLiftIntegralClosureKtil h g a) hx

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_mem_eq_avg_of_mem_integralClosureKtilSpan [Fintype (kummerGaloisSubgroup C)] (I : Ideal C.Sn) {w : E} (hw : w ∈ integralClosureKtilSpan C O₁ I) :
    ∀ t ∈ integralClosureKtil C O₁, ∃ i ∈ I, (i : E) = galoisAverage C (kummerGaloisSubgroup C) (t * w) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    intro t ht
    have hfix : ∀ g ∈ kummerGaloisSubgroup C, galoisLift C g (i : E) = i := fun g hg =>
      galoisLift_apply_of_mem_kummerGaloisSubgroup (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hg (mem_Sn.1 i.2).2.2
    refine ⟨⟨galoisAverage C (kummerGaloisSubgroup C) t, IsLocalizedIntegralClosure.integralClosureKummerField_le_Sn h (IsLocalizedIntegralClosure.avg_mem_integralClosureKummerField h ht)⟩ * i, I.mul_mem_left _ hi, ?_⟩
    rw [galoisAverage_mul_of_fixed hfix, Subalgebra.coe_mul]
  | zero =>
    intro t _
    refine ⟨0, I.zero_mem, ?_⟩
    rw [mul_zero, galoisAverage_zero, ZeroMemClass.coe_zero]
  | add x y _ _ hx hy =>
    intro t ht
    obtain ⟨i₁, hi₁, e₁⟩ := hx t ht
    obtain ⟨i₂, hi₂, e₂⟩ := hy t ht
    refine ⟨i₁ + i₂, I.add_mem hi₁ hi₂, ?_⟩
    rw [mul_add, galoisAverage_add, ← e₁, ← e₂, Subalgebra.coe_add]
  | smul a x _ hx =>
    intro t ht
    obtain ⟨i, hi, e⟩ := hx (t * a) (mul_mem ht a.2)
    refine ⟨i, hi, ?_⟩
    rw [e, integralClosureKtil_smul_def, mul_assoc]

def _root_.Foliation.AllRanks.Local.TowerCharts.conductorIntegralClosureKtilSpan (I : Ideal C.Sn) (z : E) : Ideal (integralClosureKtil C O₁) where
  carrier := {c | (c : E) * z ∈ integralClosureKtilSpan C O₁ I}
  add_mem' := fun {x y} hx hy => by
    show ((x + y : integralClosureKtil C O₁) : E) * z ∈ integralClosureKtilSpan C O₁ I
    rw [Subalgebra.coe_add, add_mul]; exact (integralClosureKtilSpan C O₁ I).add_mem hx hy
  zero_mem' := by
    show ((0 : integralClosureKtil C O₁) : E) * z ∈ integralClosureKtilSpan C O₁ I
    rw [ZeroMemClass.coe_zero, zero_mul]; exact (integralClosureKtilSpan C O₁ I).zero_mem
  smul_mem' := fun c x hx => by
    show ((c * x : integralClosureKtil C O₁) : E) * z ∈ integralClosureKtilSpan C O₁ I
    rw [Subalgebra.coe_mul, mul_assoc, ← integralClosureKtil_smul_def]; exact (integralClosureKtilSpan C O₁ I).smul_mem c hx

omit h in
theorem _root_.Foliation.AllRanks.Local.TowerCharts.mem_conductorIntegralClosureKtilSpan (I : Ideal C.Sn) (z : E) (c : integralClosureKtil C O₁) :
    c ∈ conductorIntegralClosureKtilSpan (O₁ := O₁) I z ↔ (c : E) * z ∈ integralClosureKtilSpan C O₁ I := Iff.rfl

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.tau_mem_conductorIntegralClosureKtilSpan (I : Ideal C.Sn) (z : C.Sn) :
    ∀ g ∈ kummerGaloisSubgroup C, ∀ c ∈ conductorIntegralClosureKtilSpan (O₁ := O₁) I (z : E), galoisLiftIntegralClosureKtil h g c ∈ conductorIntegralClosureKtilSpan (O₁ := O₁) I (z : E) := by
  intro g hg c hc
  rw [mem_conductorIntegralClosureKtilSpan] at hc ⊢
  have e : ((galoisLiftIntegralClosureKtil h g c : integralClosureKtil C O₁) : E) = galoisLift C g (c : E) := rfl
  rw [e, ← galoisLift_apply_of_mem_kummerGaloisSubgroup (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hg (mem_Sn.1 z.2).2.2, ← map_mul]
  exact IsLocalizedIntegralClosure.tau_mem_integralClosureKtilSpan h I hg hc

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_of_mul_mem_integralClosureKtilSpan (I : Ideal C.Sn) (z : C.Sn) {β : E} (hβ : β ∈ integralClosureKtil C O₁) (hβm : β ∉ C.maximalIdealSet)
    (hβz : β * (z : E) ∈ integralClosureKtilSpan C O₁ I) : z ∈ I := by
  classical
  haveI := IsLocalizedIntegralClosure.finiteDimensional_Ktil h; haveI := IsLocalizedIntegralClosure.isGalois_Ktil h
  haveI : Fintype (kummerGaloisSubgroup C) := Fintype.ofFinite _
  have hzE := mem_Sn.1 z.2
  have hβz' : (⟨β, hβ⟩ : integralClosureKtil C O₁) ∈ conductorIntegralClosureKtilSpan (O₁ := O₁) I (z : E) := (mem_conductorIntegralClosureKtilSpan I _ _).2 hβz
  obtain ⟨c, hcJ, hc⟩ := IsLocalizedIntegralClosure.exists_mem_forall_tau_not_mem_maximalIdealSet h _ (IsLocalizedIntegralClosure.tau_mem_conductorIntegralClosureKtilSpan h I z) hβz' hβm
  rw [mem_conductorIntegralClosureKtilSpan] at hcJ
  obtain ⟨p, hp, hN⟩ := IsLocalizedIntegralClosure.exists_nrm_eq_mul h c.2
  have hNB := IsLocalizedIntegralClosure.nrm_mem_integralClosureKtil h c.2
  have hNm := IsLocalizedIntegralClosure.nrm_not_mem_maximalIdealSet h c.2 hc
  have hNK := IsLocalizedIntegralClosure.nrm_mem_kummerFieldOverK h c.2
  have hNz : galoisNorm C (kummerGaloisSubgroup C) (c : E) * (z : E) ∈ integralClosureKtilSpan C O₁ I := by
    have e : galoisNorm C (kummerGaloisSubgroup C) (c : E) * (z : E) = (⟨p, hp⟩ : integralClosureKtil C O₁) • ((c : E) * (z : E)) := by
      rw [integralClosureKtil_smul_def, hN]; ring
    rw [e]; exact (integralClosureKtilSpan C O₁ I).smul_mem _ hcJ
  obtain ⟨i, hi, ei⟩ := IsLocalizedIntegralClosure.exists_mem_eq_avg_of_mem_integralClosureKtilSpan h I hNz 1 (integralClosureKtil C O₁).one_mem
  rw [one_mul, galoisAverage_eq_of_fixed (fun g hg => galoisLift_apply_of_mem_kummerGaloisSubgroup (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hg (mul_mem hNK hzE.2.2))] at ei
  have hNSn : galoisNorm C (kummerGaloisSubgroup C) (c : E) ∈ C.Sn := mem_Sn.2 ⟨IsLocalizedIntegralClosure.integralClosureKtil_le_R h hNB, hNB.2, hNK⟩
  have hu : IsUnit (⟨_, hNSn⟩ : C.Sn) := (IsLocalizedIntegralClosure.isUnit_Sn_iff h _).2 hNm
  have : (⟨_, hNSn⟩ : C.Sn) * z = i := Subtype.ext (by rw [Subalgebra.coe_mul]; exact ei.symm)
  rw [← Ideal.unit_mul_mem_iff_mem I hu, this]
  exact hi

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isNoetherianRing_Sn : IsNoetherianRing C.Sn := by
  haveI := IsLocalizedIntegralClosure.isRegularLocalRing_S h
  refine isNoetherianRing_of_comap_map_le (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom (fun I z hz => ?_)
  obtain ⟨β, hβ, hβm, hβz⟩ := IsLocalizedIntegralClosure.exists_mul_mem_integralClosureKtilSpan_of_mem_map h I _ (Ideal.mem_comap.1 hz)
  have ez : (((Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom z : C.S) : E) = (z : E) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion]
  rw [ez] at hβz
  exact IsLocalizedIntegralClosure.mem_of_mul_mem_integralClosureKtilSpan h I z hβ hβm hβz

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
