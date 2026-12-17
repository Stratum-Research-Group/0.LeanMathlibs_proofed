import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints
import Foliation.AllRanks.Global.InvariantIdeals.PreGoodOpenSubsets

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

theorem mem_derivationSpan_of_mem {O : Set E} (h1 : (1 : E) ∈ O) {S : Set (Derivation k E E)} {θ : Derivation k E E}
    (h : θ ∈ S) : θ ∈ derivationSpan O S :=
  ⟨1, fun _ => 1, fun _ => θ, fun _ => h1, fun _ => h, by simp⟩

set_option synthInstance.maxHeartbeats 200000

theorem isAdmissibleCover_away {A C : Subalgebra k E} {P : Set E} (hadm : IsAdmissibleCover A C P) {g : E} (hg : g ∈ A)
    (hg0 : g ≠ 0) : IsAdmissibleCover (awayIn A g) (awayIn C g) P := by
  obtain ⟨hAn, L, hL, hfin, rfl, het⟩ := hadm
  have hfr : fractionFieldIn (awayIn A g) = fractionFieldIn A := fractionFieldIn_awayIn A hg
  have hL' : fractionFieldIn (awayIn A g) ≤ L := by rw [hfr]; exact hL
  refine ⟨isIntegrallyClosed_awayIn hAn hg hg0, L, hL', finiteDimensional_extendScalars_congr hfr.symm hL hL' hfin,
    (normalizationIn_awayIn hL hg hg0).symm, ?_⟩
  intro f hf hf0
  have h := FieldCriterion.isEtaleOver_awayIn (het f hf hf0) (KummerCharts.le_awayIn A f hg) hg0
  rwa [FieldCriterion.awayIn_awayIn_comm A f g, FieldCriterion.awayIn_awayIn_comm (normalizationIn A L) f g] at h

def oSpanSubmodule (C : Subalgebra k E) (S : Set (Derivation k E E)) : Submodule C (Derivation k E E) where
  carrier := derivationSpan (C : Set E) S
  add_mem' := by
    rintro _ _ ⟨n, c, δ, hc, hδ, rfl⟩ ⟨m, c', δ', hc', hδ', rfl⟩
    refine ⟨n + m, Fin.append c c', Fin.append δ δ', fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hc j
      · rw [Fin.append_right]; exact hc' j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hδ j
      · rw [Fin.append_right]; exact hδ' j
    · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  smul_mem' := by
    rintro a _ ⟨n, c, δ, hc, hδ, rfl⟩
    refine ⟨n, fun i => (a : E) * c i, δ, fun i => mul_mem a.2 (hc i), hδ, ?_⟩
    have e : a • (∑ i, c i • δ i) = (a : E) • (∑ i, c i • δ i) := Derivation.ext fun _ => rfl
    rw [e, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]

theorem mem_oSpanSubmodule {C : Subalgebra k E} {S : Set (Derivation k E E)} {θ : Derivation k E E} :
    θ ∈ oSpanSubmodule C S ↔ θ ∈ derivationSpan (C : Set E) S := Iff.rfl

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem spec_over_of_pull_invertible {V : Model k K} (hpi : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g})
    (N : EtaleNeighborhood K V) : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (spec N.piece) X := by
  intro R' hR'
  obtain ⟨g, hg0, hgR⟩ := hpi R' (N.spec_piece_subset hR')
  by_contra hno
  push_neg at hno
  have hempty : {f | ∃ R ∈ X, Dominates R' R ∧ f ∈ π R} = (∅ : Set K) := by
    ext f; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨R, hR, hd, -⟩; exact hno R hR hd
  have hgmem : g ∈ pullback X π R' := by rw [hgR]; exact Submodule.subset_span rfl
  change g ∈ (Submodule.span R' {f | ∃ R ∈ X, Dominates R' R ∧ f ∈ π R} : Set K) at hgmem
  rw [hempty, Submodule.span_empty] at hgmem
  exact hg0 (by simpa using hgmem)

theorem exists_piGens_ne_zero (hS : FoliationSetting K F X π) {V : Model k K}
    (hpi : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g}) (N : EtaleNeighborhood K V) :
    ∃ f ∈ piGens K X π N.piece, f ≠ 0 := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  obtain ⟨S, -, hSB, ⟨f, hfS, hf0⟩, hSgen⟩ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX (isOpenIn_spec_self N.isChart_piece) (spec_over_of_pull_invertible hpi N) hπ).1 N.piece N.isChart_piece
      subset_rfl
  refine ⟨((f : K) : E), ⟨f, hSB hfS, fun R' hR' => by rw [hSgen R' hR']; exact Submodule.subset_span hfS, rfl⟩,
    fun h => hf0 (Subtype.ext (by simpa using h))⟩

set_option maxHeartbeats 2000000 in

theorem isGoodProjectiveAdmissibleCover_of_finerCover (hL5 : FinerCoverGood.{u}) : GoodStarFinerCover K F X π := by
  intro hS V hpi N C₁ C₂ had1 had2 hfrac hG1
  obtain ⟨hc, hK, hfg1, hle1, hKC1, hPA⟩ := admissibleCover_properties hS N had1
  obtain ⟨-, -, hfg2, hle2, hKC2, -⟩ := admissibleCover_properties hS N had2
  haveI : IsAlgClosed k := hS.1
  haveI : IsAlgClosed E := hS.2.2.1
  set P := piGens K X π N.piece with hPdef
  have hPC1 : P ⊆ C₁ := hPA.trans hle1
  have hPC2 : P ⊆ C₂ := hPA.trans hle2
  have hKA : K ≤ fractionFieldIn N.etaleRing := FieldCriterion.le_fracE_of_isChart K N.isChart_piece N.piece_le_etaleRing
  have hfgA : N.etaleRing.FG := etaleNeighborhood_fg N
  obtain ⟨f0, hf0P, hf00⟩ := exists_piGens_ne_zero hS hpi N

  have loc : ∀ p : Ideal N.etaleRing, p.IsPrime → ∃ g : N.etaleRing, g ∉ p ∧
      ((∀ θ ∈ foliationLogDerivationExtensions K F (awayIn C₁ (g : E)) P, ∀ x ∈ awayIn C₂ (g : E), θ x ∈ awayIn C₂ (g : E)) ∧
        foliationLogDerivationExtensions K F (awayIn C₂ (g : E)) P = derivationSpan (awayIn C₂ (g : E) : Set E) (foliationLogDerivationExtensions K F (awayIn C₁ (g : E)) P) ∧
        IsGoodAdmissibleCover K F (awayIn N.etaleRing (g : E)) (awayIn C₂ (g : E)) P) := by
    intro p hp
    obtain ⟨g, hgp, -, hgood⟩ := exists_good_away piLocallyPrincipalNbhd hS hpi N had1 hG1 p hp
    have hg0 : (g : E) ≠ 0 := fun h => hgp (by rw [show g = 0 from Subtype.ext h]; exact p.zero_mem)
    refine ⟨g, hgp, hL5 k E K hK F (awayIn N.etaleRing (g : E)) (awayIn C₁ (g : E)) P (awayIn_fg N.etaleRing hfgA _)
      (le_fractionFieldIn_awayIn K hKA g.2) (hPA.trans (KummerCharts.le_awayIn N.etaleRing _)) ⟨f0, hf0P, hf00⟩
      ⟨isAdmissibleCover_away had1 g.2 hg0, hgood⟩ (awayIn C₂ (g : E)) (isAdmissibleCover_away had2 g.2 hg0) ?_⟩
    rw [fractionFieldIn_awayIn C₁ (hle1 g.2), fractionFieldIn_awayIn C₂ (hle2 g.2)]
    exact hfrac

  have hG2 : IsFoliationGoodProjective K F C₂ P := goodStar_of_local hS N had2 (fun p hp => by
    obtain ⟨g, hgp, -, -, hgc⟩ := loc p hp
    exact ⟨g, hgp, isFoliationGoodProjective_of_isGood hgc.2⟩)
  refine ⟨hG2, ?_⟩

  classical
  let Sg : Set C₂ := {c | ∃ g : N.etaleRing, (g : E) = (c : E) ∧ g ≠ 0 ∧
      ((∀ θ ∈ foliationLogDerivationExtensions K F (awayIn C₁ (g : E)) P, ∀ x ∈ awayIn C₂ (g : E), θ x ∈ awayIn C₂ (g : E)) ∧
        foliationLogDerivationExtensions K F (awayIn C₂ (g : E)) P = derivationSpan (awayIn C₂ (g : E) : Set E) (foliationLogDerivationExtensions K F (awayIn C₁ (g : E)) P))}
  have hspan : Ideal.span Sg = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hSM⟩ := Ideal.exists_le_maximal _ hne
    have hQ : (M.comap (Subalgebra.inclusion hle2)).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨g, hgQ, h1, h2, -⟩ := loc _ hQ
    have hg0 : g ≠ 0 := fun h => hgQ (by rw [h]; exact Ideal.zero_mem _)
    exact hgQ (Ideal.mem_comap.2 (hSM (Ideal.subset_span ⟨g, rfl, hg0, h1, h2⟩)))
  have hpow : ∀ (r : C₂) (n : ℕ) (θ : Derivation k E E), (r ^ n) • θ = ((r : E) ^ n) • θ := fun r n θ =>
    Derivation.ext fun _ => rfl

  have hsub : foliationLogDerivationExtensions K F C₁ P ⊆ foliationLogDerivationExtensions K F C₂ P := by
    intro θ hθ
    have hθF := ((mem_foliationLogDerivationExtensions_iff K F C₁ P θ).1 hθ).1
    rw [mem_foliationLogDerivationExtensions_iff]
    refine ⟨hθF, fun x hx => ?_, fun x hx hxP => ?_⟩
    · have hM : θ x ∈ Submodule.span C₂ ({1} : Set E) := by
        refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ Sg hspan _ (fun r => ?_)
        obtain ⟨g, hgr, hg0, h1, -⟩ := r.2
        have hg0' : (g : E) ≠ 0 := fun h => hg0 (Subtype.ext h)
        have hθg := foliationLogDerivationExtensions_subset_awayIn K F C₁ (hle1 g.2) hg0' hPC1 hθ
        obtain ⟨n, hn⟩ := exists_pow_mul_mem C₂ (hle2 g.2) hg0'
          (h1 θ hθg x (KummerCharts.le_awayIn C₂ _ hx))
        refine ⟨n, ?_⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨⟨_, hn⟩, ?_⟩
        show (g : E) ^ n * θ x * 1 = ((r : C₂) : E) ^ n * θ x
        rw [mul_one, hgr]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hM
      rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_one]; exact c.2
    · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (Submodule.span C₂ P) Sg hspan _ (fun r => ?_)
      obtain ⟨g, hgr, hg0, -, h2⟩ := r.2
      have hg0' : (g : E) ≠ 0 := fun h => hg0 (Subtype.ext h)
      have hθg := foliationLogDerivationExtensions_subset_awayIn K F C₁ (hle1 g.2) hg0' hPC1 hθ
      have hθ2 : θ ∈ foliationLogDerivationExtensions K F (awayIn C₂ (g : E)) P := by rw [h2]; exact mem_derivationSpan_of_mem (Subalgebra.one_mem _) hθg
      have h3 := ((mem_foliationLogDerivationExtensions_iff K F _ P θ).1 hθ2).2.2 x (KummerCharts.le_awayIn C₂ _ hx)
        (spanIn_mono_ring (KummerCharts.le_awayIn C₂ _) hxP)
      obtain ⟨M, hM⟩ := exists_pow_mul_mem_span C₂ (hle2 g.2) hg0' h3
      refine ⟨M, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow, ← hgr]
      exact hM
  apply Set.Subset.antisymm
  · intro θ hθ
    show θ ∈ oSpanSubmodule C₂ (foliationLogDerivationExtensions K F C₁ P)
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ Sg hspan _ (fun r => ?_)
    obtain ⟨g, hgr, hg0, -, h2⟩ := r.2
    have hg0' : (g : E) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hθg := foliationLogDerivationExtensions_subset_awayIn K F C₂ (hle2 g.2) hg0' hPC2 hθ
    rw [h2] at hθg
    obtain ⟨n, c, δ, hc, hδ, rfl⟩ := hθg
    have ha : ∀ i, ∃ a : ℕ, (g : E) ^ a * c i ∈ C₂ := fun i => exists_pow_mul_mem C₂ (hle2 g.2) hg0' (hc i)
    have hb : ∀ i, ∃ b : ℕ, ((g : E) ^ b) • δ i ∈ foliationLogDerivationExtensions K F C₁ P := fun i =>
      exists_pow_smul_mem_foliationLogDerivationExtensions K F C₁ hfg1 (hle1 g.2) hg0' hPC1 (hδ i)
    choose a ha using ha
    choose b hb using hb
    refine ⟨∑ i, (a i + b i), ?_⟩
    rw [hpow, ← hgr, mem_oSpanSubmodule]
    refine ⟨n, fun i => (g : E) ^ (∑ j, (a j + b j) - b i) * c i, fun i => ((g : E) ^ b i) • δ i,
      fun i => ?_, hb, ?_⟩
    · have hle : a i + b i ≤ ∑ j, (a j + b j) :=
        Finset.single_le_sum (f := fun j => a j + b j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have e : (g : E) ^ (∑ j, (a j + b j) - b i) * c i = (g : E) ^ (∑ j, (a j + b j) - b i - a i) * ((g : E) ^ a i * c i) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      show (g : E) ^ (∑ j, (a j + b j) - b i) * c i ∈ C₂
      rw [e]; exact mul_mem (pow_mem (hle2 g.2) _) (ha i)
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : b i ≤ ∑ j, (a j + b j) :=
        le_trans (Nat.le_add_left _ _) (Finset.single_le_sum (f := fun j => a j + b j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))
      rw [smul_smul, smul_smul]
      dsimp only
      congr 1
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]
  · rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
    have hmem : ∀ i, c i • δ i ∈ logDerivationExtensionSubmodule K F C₂ P := fun i => by
      have e : c i • δ i = (⟨c i, hc i⟩ : C₂) • δ i := Derivation.ext fun _ => rfl
      rw [e]; exact Submodule.smul_mem _ _ (hsub (hδ i))
    exact Submodule.sum_mem (logDerivationExtensionSubmodule K F C₂ P) fun i _ => hmem i

end Foliation.AllRanks.Global.LocalGoodness
