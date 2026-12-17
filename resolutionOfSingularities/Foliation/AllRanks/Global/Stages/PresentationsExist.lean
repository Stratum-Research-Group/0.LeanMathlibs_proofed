import Foliation.AllRanks.Global.Stages.StageExamples
import Foliation.AllRanks.Global.Stages.PresentationDatum

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem mem_spanIn_iff_mem_span {R : Subalgebra k E} {S : Set E} {x : E} :
    x ∈ spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem Presentation.le_locE (B : Subalgebra k E) (Q : Ideal B) : B ≤ locE B Q := by
  intro x hx
  show x ∈ Algebra.adjoin k _
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

def idealOnSubmodule (X : Model k K) (π : IdealSheaf k K) (B : Subalgebra k E) : Submodule B E where
  carrier := idealOnChart K X π B
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨B.add_mem ha hb, fun Q hQ => ?_⟩
    rw [mem_spanIn_iff_mem_span] at *
    exact (Submodule.span _ _).add_mem (mem_spanIn_iff_mem_span.1 (ha' Q hQ)) (mem_spanIn_iff_mem_span.1 (hb' Q hQ))
  zero_mem' := ⟨B.zero_mem, fun Q hQ => mem_spanIn_iff_mem_span.2 (Submodule.span _ _).zero_mem⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨?_, fun Q hQ => ?_⟩
    · rw [Subalgebra.smul_def]; exact B.mul_mem c.2 ha
    · have h := (Submodule.span (locE B Q) _).smul_mem
        (⟨(c : E), Presentation.le_locE B Q c.2⟩ : locE B Q) (mem_spanIn_iff_mem_span.1 (ha' Q hQ))
      rw [Subalgebra.smul_def] at h ⊢
      exact mem_spanIn_iff_mem_span.2 h

theorem mem_idealOnSubmodule (X : Model k K) (π : IdealSheaf k K) (B : Subalgebra k E) (x : E) :
    x ∈ idealOnSubmodule K X π B ↔ x ∈ idealOnChart K X π B := Iff.rfl

theorem mem_spanIn_idealOnChart_iff (X : Model k K) (π : IdealSheaf k K) (B : Subalgebra k E) (x : E) :
    x ∈ spanIn B (idealOnChart K X π B) ↔ x ∈ idealOnChart K X π B := by
  rw [mem_spanIn_iff_mem_span]
  constructor
  · intro h
    exact (Submodule.span_le (p := idealOnSubmodule K X π B)).2 (fun y hy => hy) h
  · intro h
    exact Submodule.subset_span h

theorem derivation_bracket_smul_left (c : E) (θ η : Derivation k E E) :
    ⁅c • θ, η⁆ = c • ⁅θ, η⁆ - (η c) • θ := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.sub_apply,
    Derivation.leibniz]
  ring

theorem derivation_bracket_smul_right (c : E) (θ η : Derivation k E E) :
    ⁅θ, c • η⁆ = c • ⁅θ, η⁆ + (θ c) • η := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.add_apply,
    Derivation.leibniz]
  ring

theorem bracket_mem_extendedFoliation_of_involutive (F : Submodule K (Derivation k K K)) (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) :
    ∀ θ ∈ Statement.RationalCharts.extendedFoliation K F, ∀ η ∈ Statement.RationalCharts.extendedFoliation K F, ⁅θ, η⁆ ∈ Statement.RationalCharts.extendedFoliation K F := by
  have base : ∀ θ ∈ {θ : Derivation k E E | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)},
      ∀ η ∈ {θ : Derivation k E E | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)},
      ⁅θ, η⁆ ∈ Statement.RationalCharts.extendedFoliation K F := by
    rintro θ ⟨D, hD, hθ⟩ η ⟨D', hD', hη⟩
    apply Submodule.subset_span
    refine ⟨⁅D, D'⁆, hinv D hD D' hD', fun a => ?_⟩
    rw [Derivation.commutator_apply, Derivation.commutator_apply, hη, hθ, hθ, hη]
    simp
  have step1 : ∀ θ ∈ {θ : Derivation k E E | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)},
      ∀ η ∈ Statement.RationalCharts.extendedFoliation K F, ⁅θ, η⁆ ∈ Statement.RationalCharts.extendedFoliation K F := by
    intro θ hθ η hη
    induction hη using Submodule.span_induction with
    | mem η h => exact base θ hθ η h
    | zero => simp
    | add η η' _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
    | smul c η hη' h =>
      rw [derivation_bracket_smul_right]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hη')
  intro θ hθ η hη
  induction hθ using Submodule.span_induction with
  | mem θ h => exact step1 θ h η hη
  | zero => simp
  | add θ θ' _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
  | smul c θ hθ' h =>
    rw [derivation_bracket_smul_left]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hθ')

theorem derivation_finsetSum_apply_subalgebra {C : Subalgebra k E} {ι : Type*} (s : Finset ι) (f : ι → Derivation k C C) (x : C) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

theorem mem_foliationLogDerivations_iff (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (V : Derivation k C C) :
    V ∈ InvariantIdeals.foliationLogDerivations K F C P ↔ V ∈ Statement.RationalCharts.foliationOn K F C ∧
      ∀ x : C, (x : E) ∈ spanIn C P → ((V x : C) : E) ∈ spanIn C P := Iff.rfl

theorem tsharp_basis_expansion_apply (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) {ρ : ℕ}
    (bas : Module.Basis (Fin ρ) C (InvariantIdeals.foliationLogDerivations K F C P)) (t : InvariantIdeals.foliationLogDerivations K F C P) (x : C) :
    ((t : Derivation k C C) x : E) = ∑ a, ((bas.repr t a : C) : E) * (((bas a : Derivation k C C) x : C) : E) := by
  have h := congrArg (fun s : InvariantIdeals.foliationLogDerivations K F C P => (((s : Derivation k C C) x : C) : E)) (bas.sum_repr t)
  simp only [Submodule.coe_sum, Submodule.coe_smul, derivation_finsetSum_apply_subalgebra, Derivation.smul_apply, smul_eq_mul] at h
  rw [← h, AddSubmonoidClass.coe_finsetSum]
  simp only [MulMemClass.coe_mul]

set_option synthInstance.maxHeartbeats 400000 in
theorem tsharp_basis_coeff_eq_zero (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) {ρ : ℕ}
    (bas : Module.Basis (Fin ρ) C (InvariantIdeals.foliationLogDerivations K F C P)) (c : Fin ρ → C)
    (hc : ∀ x : C, ∑ a, c a * (bas a : Derivation k C C) x = 0) : c = 0 := by
  have h1 := bas.repr_sum_self c
  have h0 : (∑ i, c i • bas i) = 0 := ?_
  · rw [h0, map_zero] at h1
    rw [← h1]; rfl
  apply Subtype.ext
  apply Derivation.ext
  intro x
  simp only [Submodule.coe_sum, Submodule.coe_smul, derivation_finsetSum_apply_subalgebra, Derivation.smul_apply, smul_eq_mul,
    Submodule.coe_zero, Derivation.zero_apply]
  exact hc x

theorem exists_presentation_at_chart (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hinv : ∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) (C : Subalgebra k E)
    (hg : InvariantIdeals.IsFoliationGood K F C (idealOnChart K X π C)) :
    ∃ (δ : Fin (Module.finrank K F) → IntDerivation C)
      (cT : Fin (Module.finrank K F) → Fin (Module.finrank K F) → Fin (Module.finrank K F) → C)
      (pi : Ideal C),
      (∀ a a' x, δ a (δ a' x) - δ a' (δ a x) = ∑ c, cT a a' c * δ c x) ∧
      (∀ a, ∀ x ∈ pi, δ a x ∈ pi) ∧
      (∀ c : Fin (Module.finrank K F) → C, (∀ x, ∑ a, c a * δ a x = 0) → c = 0) ∧
      Subtype.val '' (pi : Set C) = idealOnChart K X π C ∧
      ∃ θ : Fin (Module.finrank K F) → Derivation k E E, (∀ a, θ a ∈ foliationLogTangent K F X π C) ∧
        (∀ a (x : C), ((δ a x : C) : E) = θ a (x : E)) ∧
        ∀ θ' ∈ foliationLogTangent K F X π C, ∃ f : Fin (Module.finrank K F) → C, ∀ x ∈ C,
          θ' x = ∑ a, (f a : E) * θ a x := by
  classical
  obtain ⟨⟨hfree, hfin, hrk⟩, -⟩ := hg
  let bas := Module.finBasisOfFinrankEq C (InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C)) hrk
  have hP : ∀ x : E, x ∈ spanIn C (idealOnChart K X π C) ↔ x ∈ idealOnChart K X π C := mem_spanIn_idealOnChart_iff K X π C
  let V : Fin (Module.finrank K F) → Derivation k C C := fun a => (bas a : Derivation k C C)
  have hV : ∀ a, V a ∈ InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C) := fun a => (bas a).2
  have hext : ∀ a, ∃ θ ∈ Statement.RationalCharts.extendedFoliation K F, ∀ s : C, θ (s : E) = ((V a s : C) : E) :=
    fun a => ((mem_foliationLogDerivations_iff K F C _ _).1 (hV a)).1
  choose θ hθF hθ using hext
  have hlog : ∀ a (x : C), (x : E) ∈ idealOnChart K X π C → ((V a x : C) : E) ∈ idealOnChart K X π C :=
    fun a x hx => (hP _).1 (((mem_foliationLogDerivations_iff K F C _ _).1 (hV a)).2 x ((hP _).2 hx))
  let δ : Fin (Module.finrank K F) → IntDerivation C := fun a =>
    Presentation.derivationOfLeibniz (V a) (fun x y => map_add _ x y)
      (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  have hδ : ∀ a x, δ a x = V a x := fun a x => rfl

  have hW : ∀ a a', ⁅V a, V a'⁆ ∈ InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C) := by
    intro a a'
    refine (mem_foliationLogDerivations_iff K F C _ _).2 ⟨⟨⁅θ a, θ a'⁆, bracket_mem_extendedFoliation_of_involutive K F hinv _ (hθF a) _ (hθF a'), fun s => ?_⟩, fun x hx => ?_⟩
    · rw [Derivation.commutator_apply, Derivation.commutator_apply, hθ a' s, hθ a (V a' s), hθ a s,
        hθ a' (V a s)]
      simp
    · rw [hP] at hx ⊢
      rw [Derivation.commutator_apply]
      have h1 := hlog a _ (hlog a' x hx)
      have h2 := hlog a' _ (hlog a x hx)
      have := (idealOnSubmodule K X π C).sub_mem h1 h2
      rw [mem_idealOnSubmodule] at this
      simpa using this
  let cT : Fin (Module.finrank K F) → Fin (Module.finrank K F) → Fin (Module.finrank K F) → C :=
    fun a a' c => bas.repr ⟨⁅V a, V a'⁆, hW a a'⟩ c
  let pi : Ideal C := (idealOnSubmodule K X π C).comap (Algebra.linearMap C E)
  have hpi : ∀ x : C, x ∈ pi ↔ (x : E) ∈ idealOnChart K X π C := fun x => Iff.rfl
  refine ⟨δ, cT, pi, ?_, ?_, ?_, ?_, θ, ?_, ?_, ?_⟩
  · intro a a' x
    apply Subtype.val_injective
    have h := tsharp_basis_expansion_apply K F C _ bas ⟨⁅V a, V a'⁆, hW a a'⟩ x
    simp only [Derivation.commutator_apply] at h
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h
  · intro a x hx
    exact (hpi _).2 (hlog a x ((hpi x).1 hx))
  · intro c hc
    exact tsharp_basis_coeff_eq_zero K F C _ bas c hc
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hpi x).1 hx
    · intro hy; exact ⟨⟨y, hy.1⟩, (hpi _).2 hy, rfl⟩
  · intro a
    refine ⟨hθF a, fun b hb => ?_, fun f hf => ?_⟩
    · rw [hθ a ⟨b, hb⟩]; exact (V a ⟨b, hb⟩).2
    · rw [hθ a ⟨f, hf.1⟩]; exact hlog a ⟨f, hf.1⟩ hf
  · intro a x; rw [hθ a x]; rfl
  · rintro θ' ⟨hF', hB', hI'⟩
    let L : C →ₗ[k] C :=
      { toFun := fun x => ⟨θ' x, hB' x x.2⟩
        map_add' := fun x y => Subtype.ext (show θ' ((x : E) + y) = θ' x + θ' y from map_add θ' _ _)
        map_smul' := fun r x => Subtype.ext (show θ' (r • (x : E)) = r • θ' x from θ'.map_smul r _) }
    let V' : Derivation k C C := Derivation.mk' L (fun x y => Subtype.ext (by
      show θ' ((x : E) * y) = (x : E) * θ' y + (y : E) * θ' x
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]))
    have hV' : V' ∈ InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C) := by
      refine (mem_foliationLogDerivations_iff K F C _ _).2 ⟨⟨θ', hF', fun s => rfl⟩, fun x hx => ?_⟩
      rw [hP] at hx ⊢
      exact hI' _ hx
    refine ⟨fun a => bas.repr ⟨V', hV'⟩ a, fun x hx => ?_⟩
    have h := tsharp_basis_expansion_apply K F C _ bas ⟨V', hV'⟩ ⟨x, hx⟩
    have e1 : ((V' ⟨x, hx⟩ : C) : E) = θ' x := rfl
    rw [← e1, h]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg _ (hθ a ⟨x, hx⟩).symm

theorem isAlgebraic_over_of_toE_le (hKE : Algebra.IsAlgebraic K E) (R : Subalgebra k K) (hR : IsAffineChart R) (A : Subalgebra k E)
    (hle : Statement.mapToExtension K R ≤ A) (y : E) : IsAlgebraic A y := by
  letI : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := E) (fun _ => rfl)
  haveI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 Subtype.val_injective
  haveI : IsFractionRing R K := IsFractionRing.of_field (R := R) (K := K) (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hR.2.1 z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  have h1 : IsAlgebraic R y := (IsFractionRing.isAlgebraic_iff R K E).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨p, hp, hpy⟩ := h1
  have hmem : ∀ r : R, algebraMap R E r ∈ A := fun r => hle (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
  let φ : R →+* A := (algebraMap R E).codRestrict A hmem
  have hφ : Function.Injective φ := by
    intro r s h
    have h' : ((φ r : A) : E) = ((φ s : A) : E) := congrArg Subtype.val h
    apply Subtype.val_injective
    apply Subtype.val_injective
    exact h'
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).2 hp, ?_⟩
  have hc : (algebraMap A E).comp φ = algebraMap R E := RingHom.ext fun _ => rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
  exact hpy

end

open Stages in

theorem presentationSystemExists_holds {k E : Type u} [Field k] [Field E] [Algebra k E] :
    PresentationSystemExists (k := k) (E := E) goodFnOfIsGood := by
  classical
  intro hk hk0 hE K hKE F X π V Y CS hcov
  obtain ⟨hinv, -, -, -, -, -, -, -, hcs, -⟩ := hcov
  haveI : Fintype CS.ι := CS.fin
  have hg : ∀ c, InvariantIdeals.IsFoliationGood K F (CS.admissibleCover c) (idealOnChart K X π (CS.admissibleCover c)) := fun c => (hcs c).2.2.2.1
  have hAB : ∀ c, CS.admissibleCover c ≤ CS.chart c := fun c => (hcs c).2.2.2.2.2.1
  choose δ cT pi hbrk hlog hind hpi θ hθ using fun c => exists_presentation_at_chart K F X π hinv (CS.admissibleCover c) (hg c)

  have hfg : ∀ c, ∃ t : Finset E, Algebra.adjoin k (t : Set E) = CS.chart c := fun c => (hcs c).2.2.2.2.2.2.1.1
  choose t ht using hfg
  let m : CS.ι → ℕ := fun c => (t c).card
  let n : ℕ := Finset.univ.sup m
  have hmem : ∀ c (z : E), z ∈ t c → z ∈ CS.chart c := fun c z hz => ht c ▸ Algebra.subset_adjoin hz
  let b : (c : CS.ι) → Fin n → CS.chart c := fun c i =>
    if h : (i : ℕ) < m c then ⟨((t c).equivFin.symm ⟨i, h⟩ : E), hmem c _ ((t c).equivFin.symm ⟨i, h⟩).2⟩
    else 0
  have hb : ∀ c (z : E) (hz : z ∈ t c), ∃ i, b c i = ⟨z, hmem c z hz⟩ := by
    intro c z hz
    let j := (t c).equivFin ⟨z, hz⟩
    have hjn : (j : ℕ) < n := lt_of_lt_of_le j.2 (Finset.le_sup (f := m) (Finset.mem_univ c))
    refine ⟨⟨j, hjn⟩, ?_⟩
    apply Subtype.ext
    simp only [b]
    split_ifs with h
    · simp [j]
    · exact absurd j.2 h
  let P : PresentationSystem K CS (Module.finrank K F) n :=
    ⟨hAB, δ, cT, pi, b, fun c => Presentation.presentationAction (n := n) (δ c)⟩
  refine ⟨Module.finrank K F, n, P, fun c => ⟨?_, Presentation.presentationAction_isPresentationAction (δ c), hpi c, θ c, hθ c⟩⟩
  letI := algebraOfLe (P.base_le c)
  haveI : IsScalarTower k (CS.admissibleCover c) (CS.chart c) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hAfg : (CS.admissibleCover c).FG := (hcs c).2.2.1.2.1.1
  haveI : Algebra.FiniteType k (CS.admissibleCover c) := ⟨(Subalgebra.fg_top (CS.admissibleCover c)).2 hAfg⟩
  refine ⟨inferInstance, inferInstance, Algebra.FiniteType.isNoetherianRing k (CS.admissibleCover c), ?_, ?_, ?_, ?_,
    hbrk c, hlog c, hind c⟩
  · intro m' hm'
    have h : IsUnit ((m' : k)) := (Nat.cast_ne_zero.2 hm').isUnit
    simpa using h.map (algebraMap k (CS.admissibleCover c))
  · intro x y h
    exact Subalgebra.inclusion_injective _ h
  · refine ⟨fun y => ?_⟩
    have h := isAlgebraic_over_of_toE_le K hKE (CS.base c) (hcs c).1 (CS.admissibleCover c) (hcs c).2.2.1.1 (y : E)
    let f : CS.chart c →ₐ[CS.admissibleCover c] E := { (CS.chart c).val.toRingHom with commutes' := fun _ => rfl }
    exact (isAlgebraic_algHom_iff f Subtype.val_injective).1 h
  · rw [eq_top_iff]
    intro y _
    have key : Algebra.adjoin k (t c : Set E) ≤
        ((Algebra.adjoin (CS.admissibleCover c) (Set.range (b c))).restrictScalars k).map (CS.chart c).val := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      obtain ⟨i, hi⟩ := hb c z hz
      exact ⟨b c i, (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin ⟨i, rfl⟩), by rw [hi]; rfl⟩
    rw [ht c] at key
    obtain ⟨y', hy', hyy⟩ := key y.2
    have : y' = y := Subtype.ext hyy
    subst this
    exact (Subalgebra.mem_restrictScalars k).1 hy'

end Foliation.AllRanks.Global.Stages
