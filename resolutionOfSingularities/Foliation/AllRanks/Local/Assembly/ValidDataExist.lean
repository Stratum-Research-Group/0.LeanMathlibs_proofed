import Foliation.AllRanks.Local.Slicing.KummerRenamingEssEtale
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.Curves.Local.Derivations.EmbeddingIntoCompletedAlgClosure

universe u

namespace Foliation.AllRanks.Local.Assembly

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem isField_of_mem_iff_intermediateField {K : IntermediateField k E} {S : Subalgebra k E} (h : ∀ x, x ∈ S ↔ x ∈ K) : IsField S :=
  ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ⟨⟨(a : E)⁻¹, (h _).2 (inv_mem ((h _).1 a.2))⟩,
    Subtype.ext (mul_inv_cancel₀ fun h0 => ha (Subtype.ext h0))⟩⟩

theorem isRegularLocalRing_of_isField {S : Type u} [CommRing S] (h : IsField S) : IsRegularLocalRing S := by
  letI := h.toField
  infer_instance

theorem module_free_of_isField {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M] (h : IsField S) (N : Submodule S M) :
    Module.Free S N := by
  letI := h.toField
  exact Module.Free.of_divisionRing S N

theorem isPartOfRegularSystem_empty_of_isField {S : Type u} [CommRing S] [IsLocalRing S] (h : IsField S) (x : Fin 0 → S) : CodimOne.Local.Statement.IsPartOfRegularSystem x := by
  refine ⟨0, Fin.elim0, ?_, ?_⟩
  · rw [isField_iff_maximalIdeal_eq.1 h]; simp
  · rw [ringKrullDim_eq_zero_of_isField h]; simp

set_option synthInstance.maxHeartbeats 200000 in
theorem isFreeStronglyGoodAt_empty_of_isField {K : IntermediateField k E} (F : Submodule K (Derivation k K K)) {S : Subalgebra k E} (h : IsField S)
    [Algebra.EssFiniteType k S] (x : Fin 0 → S) : IsFreeStronglyGoodAt K F S x := by
  haveI := isRegularLocalRing_of_isField h
  have hm : maximalIdeal S = ⊥ := isField_iff_maximalIdeal_eq.1 h
  haveI : Module.Finite S (Derivation k S S) := by
    letI := h.toField
    exact Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation k S (M := S))
  refine ⟨inferInstance, ?_, Module.Finite.iff_fg.2 (IsNoetherian.noetherian _), 0, 0, Fin.elim0, Fin.elim0, Fin.elim0,
    ⟨fun j => j.elim0, fun Y hY => ⟨Fin.elim0, ?_⟩, fun _ _ j => j.elim0⟩,
    ⟨fun j => j.elim0, fun g hg => ⟨Fin.elim0, ?_⟩, fun _ _ j => j.elim0⟩, fun j => j.elim0,
    fun cv hcv => absurd (Subsingleton.elim _ _) hcv⟩
  · exact module_free_of_isField h _
  · have : Y = 0 := Derivation.ext fun f => by have := hY.2 f; rwa [hm] at this
    rw [this]; simp
  · have : g = 0 := by have := hg.1; rwa [hm] at this
    rw [this]; simp

noncomputable def trivialBoundaryData (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E)
    (ρ : A →ₐ[k] Ω) (g : A) : UniformizationData k Ω E :=
  ⟨K, F, A, ⊥, 0, 1, Fin.elim0, Fin.elim0, ρ, {g}, {addValReal (ρ g)}, ∅⟩

theorem isValid_trivialBoundaryData [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) [Algebra.IsAlgebraic K E] (hK : K.FG) {n : ℕ}
    (hn : Algebra.trdeg k K = n) (F : Submodule K (Derivation k K K)) (hF : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F)
    (A : Subalgebra k E) (hAK : (A : Set E) ⊆ K) (hfg : A.FG)
    (hfr : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hno : IsIntegrallyClosed A) (ρ : A →ₐ[k] Ω)
    (hρ : Function.Injective ρ) (hint : ∀ a, ‖ρ a‖ ≤ 1) (hS : IsCompletedAlgClosureSetup (IntermediateField.adjoin k (Set.range ρ)))
    (g : A) (hg0 : g ≠ 0) (hg : ‖ρ g‖ < 1) :
    (trivialBoundaryData K F A ρ g).IsValid n (Module.finrank K F) ∧ (trivialBoundaryData K F A ρ g).StandingConventions := by
  classical
  have hp : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hO : ∀ x, x ∈ localizationAt A ⊥ ↔ x ∈ K := fun x => ⟨mem_of_mem_localizationAt_of_subset K A ⊥ hAK x, fun hx => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x hx
    exact (mem_localizationAt_iff A ⊥ hp _).2 ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hb0 (congrArg Subtype.val h), rfl⟩⟩
  have hint' : ∀ x ∈ K, IsIntegral (localizationAt A ⊥) x := fun x hx => isIntegral_algebraMap (x := (⟨x, (hO x).2 hx⟩ : localizationAt A ⊥))
  have hadj : ∀ s : Set E, s ⊆ K → ∀ x, x ∈ IntermediateField.adjoin K s ↔ x ∈ K := fun s hs x =>
    ⟨fun hx => by
      have : IntermediateField.adjoin K s ≤ ⊥ := IntermediateField.adjoin_le_iff.2 fun z hz => ⟨⟨z, hs hz⟩, rfl⟩
      obtain ⟨y, rfl⟩ := this hx
      exact y.2, fun hx => (IntermediateField.adjoin K s).algebraMap_mem ⟨x, hx⟩⟩
  have hN : ∀ x, x ∈ Statement.RationalCharts.kummerNormalization K (localizationAt A ⊥) (Fin.elim0 : Fin 0 → E) 1 ↔ x ∈ K := fun x => by
    have hs : (Set.range (Fin.elim0 : Fin 0 → E) ∪ {z : E | z ^ 1 = 1}) ⊆ K := by
      rintro z (⟨i, -⟩ | hz)
      · exact i.elim0
      · rw [show z = 1 by simpa using hz]; exact one_mem K
    exact ⟨fun h => (hadj _ hs x).1 h.2, fun h => ⟨hint' x h, (hadj _ hs x).2 h⟩⟩
  have hL : ∀ M : Ideal (Statement.RationalCharts.kummerNormalization K (localizationAt A ⊥) (Fin.elim0 : Fin 0 → E) 1), M.IsMaximal → ∀ x, x ∈ localizationAt _ M ↔ x ∈ K :=
    fun M hM x => ⟨mem_of_mem_localizationAt_of_subset K _ M (fun z hz => (hN z).1 hz) x, fun h => le_localizationAt _ M hM.isPrime ((hN x).2 h)⟩
  have hsh : ∀ x, x ∈ (trivialBoundaryData K F A ρ g).boundaryNormalization ↔ x ∈ K := fun x => by
    have hs : Set.range (Fin.elim0 : Fin 0 → E) ⊆ K := by rintro z ⟨i, -⟩; exact i.elim0
    exact ⟨fun h => (hadj _ hs x).1 h.2, fun h => ⟨hint' x h, (hadj _ hs x).2 h⟩⟩
  have hρg : ρ g ≠ 0 := fun h => hg0 (hρ (h.trans (map_zero ρ).symm))
  have hpos : 0 < addValReal (ρ g) := neg_pos.2 (Real.log_neg (norm_pos_iff.2 hρg) hg)
  refine ⟨⟨⟨⟨inferInstance, ‹Algebra.IsAlgebraic K E›, hK, hn, rfl, hF, hAK, hfg, hfr, hno, hp,
    ⟨one_pos, fun i => i.elim0, fun i => i.elim0, fun M hM => ?_⟩, ?_, (RingHom.injective_iff_ker_eq_bot _).1 hρ, hint,
    hS.norm_algebraMap_eq_one, hS.exists_norm_ne_one, hS.isAlgClosed, hS.completeSpace, fun a ha h => hg0 ?_, fun γ hγ => ?_, fun a ha => ?_⟩,
    fun M hM => ⟨Fin.elim0, fun i => i.elim0, ?_⟩⟩, hS⟩, fun i => i.elim0, g, Finset.mem_singleton_self g, hg,
    Finset.mem_singleton_self _⟩
  · have hf := isField_of_mem_iff_intermediateField (hL M hM)
    exact ⟨isRegularLocalRing_of_isField hf, Fin.elim0, fun i => i.elim0, @isPartOfRegularSystem_empty_of_isField _ _ (isRegularLocalRing_of_isField hf).toIsLocalRing hf _⟩
  · haveI := isRegularLocalRing_of_isField (isField_of_mem_iff_intermediateField hsh)
    exact ⟨inferInstance, fun z => ⟨z, (hO _).2 ((hsh _).1 z.2), by simp⟩⟩
  · rw [← Finset.mem_singleton.1 ha]; exact h
  · rw [Finset.mem_singleton.1 hγ]
    exact ⟨Submodule.subset_span ⟨ρ g, ⟨IntermediateField.subset_adjoin k (Set.range ρ) ⟨g, rfl⟩, hρg⟩, rfl⟩, hpos⟩
  · exact absurd ha (Finset.notMem_empty a)
  · have e : localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A ⊥) (Fin.elim0 : Fin 0 → E) 1) M = localizationAt A ⊥ :=
      Subalgebra.ext fun x => (hL M hM x).trans (hO x).symm
    haveI : Algebra.EssFiniteType k (localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A ⊥) (Fin.elim0 : Fin 0 → E) 1) M) :=
      by rw [e]; exact essFiniteType_localizationAt_of_fg A ⊥ hp hfg
    exact isFreeStronglyGoodAt_empty_of_isField F (isField_of_mem_iff_intermediateField (hL M hM)) _

end Foliation.AllRanks.Local.Assembly
