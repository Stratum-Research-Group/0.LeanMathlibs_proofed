import Foliation.AllRanks.Global.EtaleSpreading.LogTangentCommonBasis
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodTransport
import Foliation.Statement.AnyRankReduction

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts IsLocalRing Classical Local.GoodLocus

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_locAt_eq_of_eq_on (C : Subalgebra k E) (Q : Ideal C) (hQ : Q.IsPrime) (D : Derivation k (localizationAt C Q) (localizationAt C Q))
    (ze : Derivation k E E) (h : ∀ c : C, ((D ⟨c, Local.Slicing.le_localizationAt C Q hQ c.2⟩ : localizationAt C Q) : E) = ze c)
    (z : localizationAt C Q) : ((D z : localizationAt C Q) : E) = ze z := by
  obtain ⟨a, b, hb, hz⟩ := (Local.Slicing.mem_localizationAt_iff C Q hQ _).1 z.2
  have hb0 : (b : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime C Q hQ hb
  have hle := Local.Slicing.le_localizationAt C Q hQ
  let bO : localizationAt C Q := ⟨b, hle b.2⟩
  let aO : localizationAt C Q := ⟨a, hle a.2⟩
  have key : bO * z = aO := Subtype.ext (by
    show (b : E) * (z : E) = a
    rw [hz]; field_simp)
  have h1 := congrArg (fun w : localizationAt C Q => (w : E)) (congrArg D key)
  simp only [Derivation.leibniz, smul_eq_mul] at h1
  push_cast at h1
  have hDb : ((D bO : localizationAt C Q) : E) = ze b := h b
  have hDa : ((D aO : localizationAt C Q) : E) = ze a := h a
  rw [hDb, hDa] at h1
  have hzE : (b : E) * (z : E) = a := by rw [hz]; field_simp
  have h2 : ze ((b : E) * (z : E)) = ze a := by rw [hzE]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have h3 : (b : E) * ((D z : localizationAt C Q) : E) = (b : E) * ze z := by
    have : (b : E) * ((D z : localizationAt C Q) : E) + (z : E) * ze b = (b : E) * ze z + (z : E) * ze b := by
      rw [h1, h2]
    exact add_right_cancel this
  exact mul_left_cancel₀ hb0 h3

section Bridge

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem conjDer_localizeDerivationModule_mem_TTO_locAt (C : Subalgebra k E) (Q : Ideal C) [hQ : Q.IsPrime] [IsLocalRing (localizationAt C Q)]
    {ι : Type*} (x : ι → E) (hx : ∀ i, x i ∈ C) :
    ∀ δ ∈ Statement.localizeDerivationModule (logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C))) Q,
      conjDerivation (localizationEquivLocAt C Q) δ ∈ logFoliationOn K F (localizationAt C Q) (fun i => (⟨x i, Local.Slicing.le_localizationAt C Q hQ (hx i)⟩ : localizationAt C Q)) := by
  intro δ hδ
  have hle := Local.Slicing.le_localizationAt C Q hQ
  induction hδ using Submodule.span_induction with
  | mem δ hmem =>
    obtain ⟨θ, hθ, hδθ⟩ := hmem
    obtain ⟨hlog, ze, hzeF, hze⟩ := (mem_TTO_iff K F C _ θ).1 hθ

    have hC : ∀ c : C, ((conjDerivation (localizationEquivLocAt C Q) δ ⟨c, hle c.2⟩ : localizationAt C Q) : E) = ze c := by
      intro c
      have e1 : (⟨(c : E), hle c.2⟩ : localizationAt C Q) = localizationEquivLocAt C Q (algebraMap C (Localization.AtPrime Q) c) :=
        Subtype.ext (localizationEquivLocAt_algebraMap C Q c).symm
      rw [e1, conjDerivation_apply_map, hδθ, localizationEquivLocAt_algebraMap, hze]
    have hall := derivation_locAt_eq_of_eq_on C Q hQ _ ze hC
    refine (mem_TTO_iff K F _ _ _).2 ⟨fun i => ?_, ze, hzeF, fun s => (hall s).symm⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hlog i)
    refine Ideal.mem_span_singleton'.2 ⟨⟨a, hle a.2⟩, Subtype.ext ?_⟩
    have h1 := hall ⟨x i, hle (hx i)⟩
    have h2 := hze ⟨x i, hx i⟩
    have h3 := congrArg Subtype.val ha
    show (a : E) * x i = ((conjDerivation (localizationEquivLocAt C Q) δ ⟨x i, hle (hx i)⟩ : localizationAt C Q) : E)
    rw [h1]
    calc (a : E) * x i = ((a * ⟨x i, hx i⟩ : C) : E) := by push_cast; rfl
      _ = ((θ ⟨x i, hx i⟩ : C) : E) := h3
      _ = ze (x i) := h2.symm
  | zero => rw [conjDerivation_zero]; exact zero_mem _
  | add δ η _ _ h1 h2 => rw [conjDerivation_add]; exact add_mem h1 h2
  | smul c δ _ h => rw [conjDerivation_smul]; exact Submodule.smul_mem _ _ h

theorem conjDer_symm_TTO_locAt_mem_localizeDerivationModule (C : Subalgebra k E) (hCfg : C.FG) (Q : Ideal C) [hQ : Q.IsPrime] [IsLocalRing (localizationAt C Q)]
    {ι : Type*} [Fintype ι] (x : ι → E) (hx : ∀ i, x i ∈ C) :
    ∀ δ' ∈ logFoliationOn K F (localizationAt C Q) (fun i => (⟨x i, Local.Slicing.le_localizationAt C Q hQ (hx i)⟩ : localizationAt C Q)),
      conjDerivation (localizationEquivLocAt C Q).symm δ' ∈ Statement.localizeDerivationModule (logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C))) Q := by
  intro δ' hδ'
  have hle := Local.Slicing.le_localizationAt C Q hQ
  obtain ⟨hlog, ze, hzeF, hze⟩ := (mem_TTO_iff K F _ _ δ').1 hδ'
  obtain ⟨N, g, hg⟩ := exists_adjoin_range_eq C hCfg
  have hgC : ∀ l, g l ∈ C := fun l => hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  choose a ha using fun i => Ideal.mem_span_singleton'.1 (hlog i)

  let z : Fin N ⊕ ι → localizationAt C Q := Sum.elim (fun l => δ' ⟨g l, hle (hgC l)⟩) a
  obtain ⟨t, htQ, α, hα⟩ := Local.Uniformization.exists_common_denominator_locAt hQ z
  have ht0 : (t : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime C Q hQ htQ
  have hzeg : ∀ l, ze (g l) = ((δ' ⟨g l, hle (hgC l)⟩ : localizationAt C Q) : E) := fun l => hze ⟨g l, hle (hgC l)⟩

  have hθC : ∀ c ∈ C, ((t : E) • ze) c ∈ C := by
    intro c hc
    rw [← hg] at hc
    refine derivation_mapsTo_adjoin_of_gens C ((t : E) • ze) hg.le (fun l => ?_) c hc
    rw [Derivation.smul_apply, smul_eq_mul, hzeg]
    have := hα (Sum.inl l)
    simp only [z, Sum.elim_inl] at this
    rw [← this]; exact (α _).2

  have hzeO : ∀ w ∈ localizationAt C Q, ze w ∈ localizationAt C Q := fun w hw => by
    rw [show w = ((⟨w, hw⟩ : localizationAt C Q) : E) from rfl, hze]; exact SetLike.coe_mem _
  have hθO : ∀ w ∈ localizationAt C Q, ((t : E) • ze) w ∈ localizationAt C Q := fun w hw => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact mul_mem (hle t.2) (hzeO w hw)
  let θ : Derivation k C C := Local.Uniformization.restrictDerivation C ((t : E) • ze) hθC
  have hθ : θ ∈ logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C)) := by
    refine (mem_TTO_iff K F C _ θ).2 ⟨fun i => ?_, (t : E) • ze, Submodule.smul_mem _ _ hzeF, fun _ => rfl⟩
    have hai := hα (Sum.inr i)
    simp only [z, Sum.elim_inr] at hai
    refine Ideal.mem_span_singleton'.2 ⟨α (Sum.inr i), Subtype.ext ?_⟩
    show (α (Sum.inr i) : E) * x i = (t : E) * ze (x i)
    have h1 : ze (x i) = ((a i : localizationAt C Q) : E) * x i := by
      have := congrArg Subtype.val (ha i)
      rw [show x i = ((⟨x i, hle (hx i)⟩ : localizationAt C Q) : E) from rfl, hze, ← this]
      push_cast; rfl
    rw [h1, hai]; ring
  let D0 : Derivation k (localizationAt C Q) (localizationAt C Q) := Local.Uniformization.restrictDerivation (localizationAt C Q) ((t : E) • ze) hθO
  have hD0 : conjDerivation (localizationEquivLocAt C Q).symm D0 ∈ {θ' : Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q) |
      ∃ θ ∈ logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C)), ∀ b : C,
        θ' (algebraMap C (Localization.AtPrime Q) b) = algebraMap C (Localization.AtPrime Q) (θ b)} := by
    refine ⟨θ, hθ, fun b => ?_⟩
    rw [conjDerivation_apply, AlgEquiv.symm_symm]
    have e1 : localizationEquivLocAt C Q (algebraMap C (Localization.AtPrime Q) b) = ⟨(b : E), hle b.2⟩ :=
      Subtype.ext (localizationEquivLocAt_algebraMap C Q b)
    rw [e1, ← localizationEquivLocAt_symm_coe C Q (θ b)]
    rfl
  let tinv : localizationAt C Q := ⟨(t : E)⁻¹, (Local.Slicing.mem_localizationAt_iff C Q hQ _).2 ⟨1, t, htQ, by simp⟩⟩
  have hδ'eq : δ' = tinv • D0 := by
    ext w
    show ((δ' w : localizationAt C Q) : E) = (t : E)⁻¹ * ((t : E) * ze w)
    rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul, hze]
  rw [hδ'eq, conjDerivation_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hD0)

theorem isStronglyGood_localizeDerivationModule_iff_isStronglyGood_TTO_locAt (C : Subalgebra k E) (hCfg : C.FG) (Q : Ideal C) [hQ : Q.IsPrime] [IsLocalRing (localizationAt C Q)]
    {ι : Type*} [Fintype ι] (x : ι → E) (hx : ∀ i, x i ∈ C) :
    IsStronglyGood (Statement.localizeDerivationModule (logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C))) Q) ↔
      IsStronglyGood (logFoliationOn K F (localizationAt C Q) (fun i => (⟨x i, Local.Slicing.le_localizationAt C Q hQ (hx i)⟩ : localizationAt C Q))) := by
  constructor
  · exact isStronglyGood_map_algEquiv (localizationEquivLocAt C Q) (conjDer_localizeDerivationModule_mem_TTO_locAt K F C Q x hx) (conjDer_symm_TTO_locAt_mem_localizeDerivationModule K F C hCfg Q x hx)
  · refine isStronglyGood_map_algEquiv (localizationEquivLocAt C Q).symm (conjDer_symm_TTO_locAt_mem_localizeDerivationModule K F C hCfg Q x hx) ?_
    rw [AlgEquiv.symm_symm]
    exact conjDer_localizeDerivationModule_mem_TTO_locAt K F C Q x hx

end Bridge

end Foliation.AllRanks.Global.EtaleSpreading
