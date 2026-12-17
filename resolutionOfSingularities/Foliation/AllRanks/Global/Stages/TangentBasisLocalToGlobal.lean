import Foliation.AllRanks.Global.Stages.DerivationLiftInitialSystem
import Foliation.AllRanks.Global.Stages.PresentationsExist
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverProof
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverLemmas

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_fracE_of_toE_chart_le (K : IntermediateField k E) (R : Subalgebra k K) (hR : IsAffineChart R) (A : Subalgebra k E)
    (hle : Statement.mapToExtension K R ≤ A) : K ≤ InvariantIdeals.fractionFieldIn A := by
  intro x hx
  obtain ⟨a, ha, b, hb, -, hab⟩ := hR.2.1 ⟨x, hx⟩
  have ha' : (a : E) ∈ A := hle (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
  have hb' : (b : E) ∈ A := hle (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)
  have e : x = (a : E) / (b : E) := by
    have := congrArg (fun z : K => (z : E)) hab
    simpa using this
  rw [e]
  exact (InvariantIdeals.fractionFieldIn A).div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem A ha') (InvariantIdeals.mem_fractionFieldIn_of_mem A hb')

theorem derivation_coeffs_eq_of_linearIndependent {ι : Type*} [Fintype ι] {ξ : ι → Derivation k E E} (hind : LinearIndependent E ξ)
    {c c' : ι → E} (h : ∑ j, c j • ξ j = ∑ j, c' j • ξ j) : c = c' := by
  have h0 : ∑ j, (c - c') j • ξ j = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have := Fintype.linearIndependent_iff.1 hind (c - c') h0
  funext j
  exact sub_eq_zero.1 (this j)

theorem derivation_sum_smul_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → E) (g : ι → κ → E)
    (ξ : κ → Derivation k E E) :
    ∑ i, e i • ∑ j, g i j • ξ j = ∑ j, (∑ i, e i * g i j) • ξ j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem module_finite_of_le_fracE_normal_chart [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ InvariantIdeals.fractionFieldIn C, IsIntegral C x → x ∈ C) (hKC : K ≤ InvariantIdeals.fractionFieldIn C) : Module.Finite K F := by
  have hch := InvariantIdeals.isChart_chartInFraction C hfg hnorm
  exact InvariantIdeals.finite_foliation_of_fg K (InvariantIdeals.fractionFieldIn C) hK hKC (InvariantIdeals.chartInFraction C) hch.1 hch.2.1 F

theorem exists_smul_extension_mem_foliationLogDerivationExtensions [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hfg : C.FG)
    (hKC : K ≤ InvariantIdeals.fractionFieldIn C) (hPC : P ⊆ C)
    (D : Derivation k K K) (hD : D ∈ F) (θ : Derivation k E E) (hθ : ∀ a : K, θ (a : E) = ((D a : K) : E)) :
    ∃ m ∈ C, m ≠ 0 ∧ m • θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F C P := by
  classical
  have hθF : θ ∈ extendedFoliation K F := Submodule.subset_span ⟨D, hD, hθ⟩
  have hθK : θ ∈ InvariantIdeals.derivationsPreserving K := fun a ha => by
    rw [show a = ((⟨a, ha⟩ : K) : E) from rfl, hθ ⟨a, ha⟩]
    exact (D ⟨a, ha⟩).2
  have hθC : θ ∈ InvariantIdeals.derivationsPreserving (InvariantIdeals.fractionFieldIn C) := InvariantIdeals.derivationsPreserving_mono K K (InvariantIdeals.fractionFieldIn C) hK le_rfl hKC θ hθK
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨d, hdC, hd0, hd⟩ := InvariantIdeals.exists_common_denominator C (s.image θ) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hyC : y ∈ C := by rw [← hs]; exact Algebra.subset_adjoin hy
    exact hθC y (InvariantIdeals.mem_fractionFieldIn_of_mem C hyC))
  have hηC : ∀ c ∈ C, (d • θ) c ∈ C := by
    refine InvariantIdeals.derivation_mapsTo_of_generators C (fun i : s => (i : E)) ?_ (d • θ) ?_
    · have : Set.range (fun i : s => (i : E)) = (s : Set E) := by ext z; simp
      rw [this, hs]
    · intro i
      rw [Derivation.smul_apply, smul_eq_mul]
      exact hd _ (Finset.mem_image.2 ⟨i, i.2, rfl⟩)
  by_cases hp : ∃ p ∈ P, p ≠ 0
  · obtain ⟨p, hpP, hp0⟩ := hp
    refine ⟨p * d, C.mul_mem (hPC hpP) hdC, mul_ne_zero hp0 hd0, ?_⟩
    refine (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F C P _).2 ⟨Submodule.smul_mem _ _ hθF, fun c hc => ?_, fun x hx _ => ?_⟩
    · rw [mul_smul, Derivation.smul_apply, smul_eq_mul]
      exact C.mul_mem (hPC hpP) (hηC c hc)
    · rw [mul_smul, Derivation.smul_apply, smul_eq_mul]
      have h1 := (Submodule.span C P).smul_mem (⟨(d • θ) x, hηC x hx⟩ : C) (Submodule.subset_span hpP)
      rw [Subalgebra.smul_def] at h1
      show p * (d • θ) x ∈ (Submodule.span C P : Set E)
      rw [mul_comm]; exact h1
  · simp only [not_exists, not_and, not_not] at hp
    refine ⟨d, hdC, hd0, (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F C P _).2 ⟨Submodule.smul_mem _ _ hθF, hηC, fun x _ hx => ?_⟩⟩
    have hle : Submodule.span C P ≤ ⊥ := Submodule.span_le.2 (fun y hy => by
      show y ∈ ((⊥ : Submodule C E) : Set E)
      rw [Submodule.bot_coe, Set.mem_singleton_iff]; exact hp y hy)
    have hx0 : x = 0 := by
      have := hle hx
      rwa [Submodule.mem_bot] at this
    rw [hx0, map_zero]
    exact (Submodule.span C P).zero_mem

theorem exists_foliationLogDerivationExtensions_basis [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hfg : C.FG)
    (hnorm : ∀ x ∈ InvariantIdeals.fractionFieldIn C, IsIntegral C x → x ∈ C) (hKC : K ≤ InvariantIdeals.fractionFieldIn C) (hPC : P ⊆ C)
    (hPG1 : InvariantIdeals.LogDerivationsFreeOfRank K F C P) :
    ∃ ξ : Fin (Module.finrank K F) → Derivation k E E,
      (∀ j, ξ j ∈ InvariantIdeals.foliationLogDerivationExtensions K F C P) ∧ LinearIndependent E ξ ∧
      (∀ t ∈ InvariantIdeals.foliationLogDerivationExtensions K F C P, ∃ a : Fin (Module.finrank K F) → C, t = ∑ j, (a j : E) • ξ j) ∧
      (∀ θ ∈ extendedFoliation K F, ∃ g : Fin (Module.finrank K F) → E, θ = ∑ j, g j • ξ j) ∧
      ∀ (D : Derivation k K K), D ∈ F → ∀ θ : Derivation k E E, (∀ a : K, θ (a : E) = ((D a : K) : E)) →
        ∃ g : Fin (Module.finrank K F) → E, (∀ j, g j ∈ InvariantIdeals.fractionFieldIn C) ∧ θ = ∑ j, g j • ξ j := by
  classical
  obtain ⟨hfree, hfin, hrk⟩ := hPG1
  let T := InvariantIdeals.foliationLogDerivations K F C P
  let bas := Module.finBasisOfFinrankEq C T hrk
  have hext : ∀ j, ∃ θ ∈ extendedFoliation K F, ∀ s : C, θ (s : E) = (((bas j : Derivation k C C) s : C) : E) :=
    fun j => (bas j).2.1
  choose ξ hξF hξ using hext
  have hξT : ∀ j, ξ j ∈ InvariantIdeals.foliationLogDerivationExtensions K F C P := fun j => ⟨hξF j, bas j, (bas j).2, hξ j⟩
  have hcomb : ∀ t ∈ InvariantIdeals.foliationLogDerivationExtensions K F C P, ∃ a : Fin (Module.finrank K F) → C, t = ∑ j, (a j : E) • ξ j := by
    rintro t ⟨-, δ, hδ, hδt⟩
    refine ⟨fun j => bas.repr ⟨δ, hδ⟩ j, ?_⟩
    apply InvariantIdeals.derivation_ext_of_agree_on_chart K hK C hKC
    intro c hc
    rw [hδt ⟨c, hc⟩]
    have h1 := tsharp_basis_expansion_apply K F C P bas ⟨δ, hδ⟩ ⟨c, hc⟩
    refine h1.trans ?_
    rw [InvariantIdeals.derivation_finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, hξ j ⟨c, hc⟩]
  have hgen : ∀ (D : Derivation k K K), D ∈ F → ∀ θ : Derivation k E E, (∀ a : K, θ (a : E) = ((D a : K) : E)) →
      ∃ g : Fin (Module.finrank K F) → E, (∀ j, g j ∈ InvariantIdeals.fractionFieldIn C) ∧ θ = ∑ j, g j • ξ j := by
    intro D hD θ hθ
    obtain ⟨m, hmC, hm0, hmT⟩ := exists_smul_extension_mem_foliationLogDerivationExtensions K hK F C P hfg hKC hPC D hD θ hθ
    obtain ⟨a, ha⟩ := hcomb _ hmT
    refine ⟨fun j => m⁻¹ * (a j : E), fun j => ?_, ?_⟩
    · exact (InvariantIdeals.fractionFieldIn C).mul_mem ((InvariantIdeals.fractionFieldIn C).inv_mem (InvariantIdeals.mem_fractionFieldIn_of_mem C hmC))
        (InvariantIdeals.mem_fractionFieldIn_of_mem C (a j).2)
    · have e1 : θ = m⁻¹ • (m • θ) := by rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
      rw [e1, ha, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
  have hFEle : extendedFoliation K F ≤ Submodule.span E (Set.range ξ) := by
    refine Submodule.span_le.2 ?_
    rintro θ ⟨D, hD, hθ⟩
    obtain ⟨g, -, hg⟩ := hgen D hD θ hθ
    rw [SetLike.mem_coe, hg]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hspan_le : Submodule.span E (Set.range ξ) ≤ extendedFoliation K F :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hξF j)
  have hspan : Submodule.span E (Set.range ξ) = extendedFoliation K F := le_antisymm hspan_le hFEle
  haveI := module_finite_of_le_fracE_normal_chart K hK F C hfg hnorm hKC
  obtain ⟨D', θ', -, -, -, hind', hFE'⟩ := InvariantIdeals.exists_extension_basis K hK F
  have hrkFE : Module.finrank E (extendedFoliation K F) = Module.finrank K F := by
    rw [hFE', finrank_span_eq_card hind', Fintype.card_fin]
  have hind : LinearIndependent E ξ := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    show _ = Module.finrank E (Submodule.span E (Set.range ξ))
    rw [hspan, hrkFE, Fintype.card_fin]
  refine ⟨ξ, hξT, hind, hcomb, fun θ hθ => ?_, hgen⟩
  rw [← hspan] at hθ
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hθ
  exact ⟨g, hg.symm⟩

theorem coeff_mem_of_forall_height_one [CharZero k] [IsAlgClosed k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C B : Subalgebra k E) (P : Set E) (hCB : C ≤ B) (hfgB : B.FG)
    (hnormB : ∀ x ∈ InvariantIdeals.fractionFieldIn B, IsIntegral B x → x ∈ B) (hKC : K ≤ InvariantIdeals.fractionFieldIn C)
    {r : ℕ} (ξ : Fin r → Derivation k E E) (hind : LinearIndependent E ξ)
    (hcomb : ∀ t ∈ InvariantIdeals.foliationLogDerivationExtensions K F C P, ∃ a : Fin r → C, t = ∑ j, (a j : E) • ξ j)
    (hgen : ∀ (D : Derivation k K K), D ∈ F → ∀ θ : Derivation k E E, (∀ a : K, θ (a : E) = ((D a : K) : E)) →
        ∃ g : Fin r → E, (∀ j, g j ∈ InvariantIdeals.fractionFieldIn C) ∧ θ = ∑ j, g j • ξ j)
    (θ : Derivation k E E) (hθF : θ ∈ extendedFoliation K F) (hθB : ∀ b ∈ B, θ b ∈ B) (c : Fin r → E)
    (hc : θ = ∑ j, c j • ξ j)
    (hloc : ∀ Q : Ideal B, Q.IsPrime → Q.height = 1 → ∀ ν : AddValuation (InvariantIdeals.fractionFieldIn B) (WithTop ℤ),
      Statement.CompleteModels.IsDivisorial k ν → InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn B) ν = (Desingularization.LogRegularModels.localizationAt B Q : Set E) →
      θ ∈ InvariantIdeals.derivationSpan (Desingularization.LogRegularModels.localizationAt B Q : Set E) (InvariantIdeals.foliationLogDerivationExtensions K F C P)) :
    ∀ j, c j ∈ B := by
  classical
  have hKB : K ≤ InvariantIdeals.fractionFieldIn B := hKC.trans (InvariantIdeals.fractionFieldIn_le_of_le hCB)
  haveI := module_finite_of_le_fracE_normal_chart K hK F B hfgB hnormB hKB
  obtain ⟨D, θ', hDF, -, hθ', hind', hFE'⟩ := InvariantIdeals.exists_extension_basis K hK F
  have hθ'' : θ ∈ Submodule.span E (Set.range θ') := hFE' ▸ hθF
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hθ''
  have hpres : ∑ i, e i • θ' i ∈ InvariantIdeals.derivationsPreserving (InvariantIdeals.fractionFieldIn B) := by
    rw [he]; exact fun a ha => InvariantIdeals.der_mem_fractionFieldIn B θ hθB ha
  have heB := InvariantIdeals.coeffs_mem_of_derivationsPreserving K (InvariantIdeals.fractionFieldIn B) hK hKB D θ' hθ' hind' e hpres
  have hg := fun i => hgen (D i) (hDF i) (θ' i) (hθ' i)
  choose g hgC hgeq using hg
  have hcfr : ∀ j, c j ∈ InvariantIdeals.fractionFieldIn B := by
    have h2 : θ = ∑ j, (∑ i, e i * g i j) • ξ j := by
      rw [← he, ← derivation_sum_smul_sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [← hgeq i]
    have h3 := derivation_coeffs_eq_of_linearIndependent hind (hc.symm.trans h2)
    intro j
    rw [congrFun h3 j]
    exact sum_mem fun i _ => (InvariantIdeals.fractionFieldIn B).mul_mem (heB i) (InvariantIdeals.fractionFieldIn_le_of_le hCB (hgC i j))
  intro j
  by_contra hcj
  obtain ⟨Q, hQ, hQh, ν, hνd, hνO, hcQ⟩ := InvariantIdeals.exists_heightOne_divisorial_not_mem' B hfgB hnormB (hcfr j) hcj
  obtain ⟨m, o, t, ho, ht, hθeq⟩ := hloc Q hQ hQh ν hνd hνO
  have ha := fun i => hcomb (t i) (ht i)
  choose a ha using ha
  have h3 : θ = ∑ j, (∑ i, o i * (a i j : E)) • ξ j := by
    rw [hθeq, ← derivation_sum_smul_sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [← ha i]
  have h4 := derivation_coeffs_eq_of_linearIndependent hind (hc.symm.trans h3)
  apply hcQ
  rw [congrFun h4 j]
  exact sum_mem fun i _ => (Desingularization.LogRegularModels.localizationAt B Q).mul_mem (ho i) (Presentation.le_locE B Q (hCB (a i j).2))

end Foliation.AllRanks.Global.Stages
