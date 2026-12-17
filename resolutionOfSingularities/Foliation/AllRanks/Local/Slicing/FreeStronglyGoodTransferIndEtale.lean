import Foliation.AllRanks.Local.Slicing.LatticeBaseChange
import Foliation.AllRanks.Local.Slicing.Defs
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodIndEtaleLocalTarget
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodFlatBaseChange
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Curves.LocalToGlobal.RegularOfLocalIndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def derivationRestrict (N : Subalgebra k E) (θ : Derivation k E E) (h : ∀ s ∈ N, θ s ∈ N) : Derivation k N N :=
  Derivation.mk'
    { toFun := fun z => ⟨θ z, h z z.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz]))

theorem derivationRestrict_apply (N : Subalgebra k E) (θ : Derivation k E E) (h : ∀ s ∈ N, θ s ∈ N) (z : N) :
    ((derivationRestrict N θ h z : N) : E) = θ z := rfl

abbrev IsLogDerivationOver (N : Subalgebra k E) {ι : Type*} (x : ι → E) (θ : Derivation k E E) : Prop :=
  (∀ s ∈ N, θ s ∈ N) ∧ ∀ i, ∃ w ∈ N, θ (x i) = x i * w

section Ext

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O O' : Subalgebra k E)

open Classical in

noncomputable def derivationExtendToExtension (V : Derivation k O O) : Derivation k O' O' :=
  if h : ∃ θ : Derivation k E E, θ ∈ extendedFoliation K F ∧ (∀ s : O, θ s = V s) ∧ (∀ s ∈ O', θ s ∈ O') then
    derivationRestrict O' (Classical.choose h) (Classical.choose_spec h).2.2 else 0

variable {K F O O'}

theorem derivationExtendToExtension_apply (huniq : ∀ θ : Derivation k E E, (∀ s ∈ O, θ s = 0) → θ = 0) {V : Derivation k O O}
    {θ : Derivation k E E} (hθ : θ ∈ extendedFoliation K F) (hθV : ∀ s : O, θ s = V s) (hθO' : ∀ s ∈ O', θ s ∈ O') :
    ∀ s : O', ((derivationExtendToExtension K F O O' V s : O') : E) = θ s := by
  have h : ∃ θ : Derivation k E E, θ ∈ extendedFoliation K F ∧ (∀ s : O, θ s = V s) ∧ (∀ s ∈ O', θ s ∈ O') := ⟨θ, hθ, hθV, hθO'⟩
  intro s
  simp only [derivationExtendToExtension, dif_pos h, derivationRestrict_apply]
  have heq : Classical.choose h = θ := by
    have h0 := huniq (Classical.choose h - θ) (fun s hs => by
      simp only [Derivation.coe_sub, Pi.sub_apply]
      rw [(Classical.choose_spec h).2.1 ⟨s, hs⟩, hθV ⟨s, hs⟩, sub_self])
    exact sub_eq_zero.1 h0
  rw [heq]

end Ext

section Main

variable [CharZero k] {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {O O' : Subalgebra k E}
  {ι : Type} {x : ι → O} {x' : ι → O'} {N : ℕ}

private theorem essentiallyEtale_self_of_isLocalRing (P : Type u) [CommRing P] [IsLocalRing P] : Algebra.EssentiallyEtale P P :=
  ⟨P, inferInstance, inferInstance, inferInstance, maximalIdeal P, inferInstance,
    ⟨(IsLocalization.atUnits P (maximalIdeal P).primeCompl (S := Localization.AtPrime (maximalIdeal P))
      (fun x hx => notMem_maximalIdeal.mp hx)).symm⟩⟩

theorem derivation_finset_sum_apply'' {R A M : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {ι' : Type*} (s : Finset ι') (f : ι' → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

theorem mem_span_extended_logDerivations_of_flat (hx : ∀ i, (x' i : E) = x i) (co : Derivation k E E →ₗ[E] (Fin N → E)) (hOO' : O ≤ O')
    (hflat : @Module.Flat O O' _ _ (Subalgebra.inclusion hOO').toRingHom.toAlgebra.toModule)
    (hΛ : ∀ θ, IsLogDerivationOver O (fun i => (x i : E)) θ ↔ ∀ n, co θ n ∈ O)
    (hΛ' : ∀ θ, IsLogDerivationOver O' (fun i => (x i : E)) θ ↔ ∀ n, co θ n ∈ O')
    (hinj : ∀ θ : Derivation k E E, co θ = 0 → ∀ s ∈ O', θ s = 0)
    (huniq : ∀ θ : Derivation k E E, (∀ s ∈ O, θ s = 0) → θ = 0)
    (L : Subfield E) (hOL : ∀ z ∈ O, z ∈ L) (hL : ∀ z ∈ L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ z = a / b)
    (hFEL : ∀ θ : Derivation k E E, (∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)) → ∀ n, co θ n ∈ L)
    (hO'of : ∀ θ, IsLogDerivationOver O (fun i => (x i : E)) θ → IsLogDerivationOver O' (fun i => (x i : E)) θ) :
    letI : Algebra O O' := (Subalgebra.inclusion hOO').toRingHom.toAlgebra
    ∀ W ∈ logFoliationOn K F O' x', W ∈ GoodLocus.extendedDerivations (logFoliationOn K F O x) (derivationExtendToExtension K F O O') := by
  letI : Algebra O O' := (Subalgebra.inclusion hOO').toRingHom.toAlgebra
  intro W hW
  obtain ⟨hlog, η, hη, hηW⟩ := hW
  have hηΛ : IsLogDerivationOver O' (fun i => (x i : E)) η := by
    refine ⟨fun s hs => ?_, fun i => ?_⟩
    · rw [hηW ⟨s, hs⟩]; exact (W ⟨s, hs⟩).2
    · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog i)
      refine ⟨w, w.2, ?_⟩
      have := hηW (x' i)
      rw [hx] at this
      rw [this, ← hw, Subalgebra.coe_mul, hx, mul_comm]
  have hco := (hΛ' η).1 hηΛ
  let Vco : Submodule E (Fin N → E) := (extendedFoliation K F).map co
  have hV : ∀ v ∈ Vco, v ∈ Submodule.span E {w | w ∈ Vco ∧ ∀ j, w j ∈ L} := by
    intro v hv
    obtain ⟨θ, hθ, rfl⟩ := hv
    have hθs : θ ∈ Submodule.span E {θ | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)} := hθ
    have : co θ ∈ (Submodule.span E {θ | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)}).map co :=
      Submodule.mem_map_of_mem hθs
    rw [Submodule.map_span] at this
    refine (Submodule.span_mono ?_) this
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ⟨Submodule.mem_map_of_mem (Submodule.subset_span hζ), hFEL ζ hζ⟩
  obtain ⟨r, y, w, hyO', hw, hsum⟩ := subspace_inf_lattice_flat_baseChange O O' hOO' hflat L hOL hL Vco hV
    (co η) (Submodule.mem_map_of_mem hη) hco
  choose ζ hζ hζco using fun l => (hw l).1
  have hζΛ : ∀ l, IsLogDerivationOver O (fun i => (x i : E)) (ζ l) := fun l => (hΛ (ζ l)).2 (by rw [hζco]; exact (hw l).2)
  let Z : Fin r → Derivation k O O := fun l => derivationRestrict O (ζ l) (hζΛ l).1
  have hZ : ∀ l, Z l ∈ logFoliationOn K F O x := by
    intro l
    refine ⟨fun i => ?_, ζ l, hζ l, fun s => rfl⟩
    obtain ⟨w', hw', hw''⟩ := (hζΛ l).2 i
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨w', hw'⟩, Subtype.ext (by rw [Subalgebra.coe_mul, mul_comm]; exact hw''.symm)⟩
  have hextZ : ∀ l, ∀ s : O', ((derivationExtendToExtension K F O O' (Z l) s : O') : E) = ζ l s := fun l =>
    derivationExtendToExtension_apply huniq (hζ l) (fun s => rfl) (hO'of (ζ l) (hζΛ l)).1
  have hco0 : co (η - ∑ l, y l • ζ l) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul]
    rw [hsum]
    simp only [hζco, sub_self]
  have hdiff := hinj _ hco0
  have hWeq : W = ∑ l, (⟨y l, hyO' l⟩ : O') • derivationExtendToExtension K F O O' (Z l) := by
    apply Derivation.ext
    intro s
    apply Subtype.ext
    have h1 : η s = ∑ l, y l * ζ l s := by
      have := hdiff s s.2
      rw [Derivation.coe_sub, Pi.sub_apply, sub_eq_zero, derivation_finset_sum_apply''] at this
      rw [this]
      rfl
    rw [← hηW s, h1, derivation_finset_sum_apply'']
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    change y l * ζ l s = ((⟨y l, hyO' l⟩ : O') * derivationExtendToExtension K F O O' (Z l) s : O')
    rw [Subalgebra.coe_mul, hextZ]
  rw [hWeq]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z l, hZ l, rfl⟩)

set_option maxHeartbeats 1000000 in

theorem gg_of_isLocalIndEtaleOver_coordinates (hx : ∀ i, (x' i : E) = x i) (co : Derivation k E E →ₗ[E] (Fin N → E))
    (hOO' : O ≤ O') (hind : IsLocalIndEtaleOver O O') [IsRegularLocalRing O] [IsLocalRing O']
    (hΛ : ∀ θ, IsLogDerivationOver O (fun i => (x i : E)) θ ↔ ∀ n, co θ n ∈ O)
    (hΛ' : ∀ θ, IsLogDerivationOver O' (fun i => (x i : E)) θ ↔ ∀ n, co θ n ∈ O')
    (hinj : ∀ θ : Derivation k E E, co θ = 0 → ∀ s ∈ O', θ s = 0)
    (huniq : ∀ θ : Derivation k E E, (∀ s ∈ O, θ s = 0) → θ = 0)
    (L : Subfield E) (hOL : ∀ z ∈ O, z ∈ L) (hL : ∀ z ∈ L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ z = a / b)
    (hFEL : ∀ θ : Derivation k E E, (∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)) → ∀ n, co θ n ∈ L)
    (hbr : ∀ θ ∈ extendedFoliation K F, ∀ η ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ extendedFoliation K F)
    (hGG : IsFreeStronglyGoodAt K F O x) : IsFreeStronglyGoodAt K F O' x' := by
  classical
  obtain ⟨hOl, hfree, hfin, hSG⟩ := hGG
  obtain ⟨h', hie⟩ := hind
  letI : Algebra O O' := (Subalgebra.inclusion hOO').toRingHom.toAlgebra
  have hie' : Algebra.LocalIndEtale O O' := hie
  haveI : IsScalarTower k O O' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalHom (algebraMap O O') := hie'.1
  haveI : IsRegularLocalRing O' := (Curves.LocalToGlobal.regularOfLocalIndEtaleOverRegular O O' hie').1
  haveI hff : Module.FaithfullyFlat O O' :=
    Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale O O O' (essentiallyEtale_self_of_isLocalRing O) hie' hie'.1
  set TT := logFoliationOn K F O x with hTT

  have hlift : ∀ V ∈ TT, ∃ θ ∈ extendedFoliation K F, (∀ s : O, θ s = V s) ∧ IsLogDerivationOver O (fun i => (x i : E)) θ := by
    intro V hV
    obtain ⟨hlog, θ, hθ, hθV⟩ := hV
    refine ⟨θ, hθ, hθV, fun s hs => ?_, fun i => ?_⟩
    · rw [hθV ⟨s, hs⟩]; exact (V ⟨s, hs⟩).2
    · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog i)
      refine ⟨w, w.2, ?_⟩
      rw [hθV (x i), ← hw, Subalgebra.coe_mul, mul_comm]
  have hO'of : ∀ θ, IsLogDerivationOver O (fun i => (x i : E)) θ → IsLogDerivationOver O' (fun i => (x i : E)) θ := fun θ h =>
    (hΛ' θ).2 (fun n => hOO' ((hΛ θ).1 h n))
  have hspec : ∀ V ∈ TT, ∃ θ ∈ extendedFoliation K F, (∀ s : O, θ s = V s) ∧ IsLogDerivationOver O (fun i => (x i : E)) θ ∧
      ∀ s : O', ((derivationExtendToExtension K F O O' V s : O') : E) = θ s := by
    intro V hV
    obtain ⟨θ, hθ, hθV, hθΛ⟩ := hlift V hV
    exact ⟨θ, hθ, hθV, hθΛ, derivationExtendToExtension_apply huniq hθ hθV (hO'of θ hθΛ).1⟩
  have hextO' : ∀ V ∈ TT, derivationExtendToExtension K F O O' V ∈ logFoliationOn K F O' x' := by
    intro V hV
    obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec V hV
    refine ⟨fun i => ?_, θ, hθ, fun s => (hsp s).symm⟩
    obtain ⟨w, hw, hw'⟩ := hθΛ.2 i
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨w, hOO' hw⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hsp, hx, hw', mul_comm]

  have hIsExt : GoodLocus.IsDerivationExtension TT (derivationExtendToExtension K F O O') := by
    refine ⟨fun X hX Y hY => ?_, fun a X hX => ?_, fun X hX f => ?_, fun X hX Y hY => ?_⟩
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      obtain ⟨η, hη, hηV, hηΛ, hsq⟩ := hspec Y hY
      apply Derivation.ext
      intro s
      apply Subtype.ext
      have := derivationExtendToExtension_apply (V := X + Y) huniq ((extendedFoliation K F).add_mem hθ hη)
        (fun s => by simp [hθV, hηV]) (fun s hs => O'.add_mem ((hO'of θ hθΛ).1 s hs) ((hO'of η hηΛ).1 s hs)) s
      rw [this]
      simp [hsp, hsq]
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      apply Derivation.ext
      intro s
      apply Subtype.ext
      have := derivationExtendToExtension_apply (V := a • X) huniq ((extendedFoliation K F).smul_mem (a : E) hθ)
        (fun s => by simp [hθV]) (fun s hs => O'.mul_mem (hOO' a.2) ((hO'of θ hθΛ).1 s hs)) s
      rw [this, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, Subalgebra.coe_mul, hsp]
      rfl
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      apply Subtype.ext
      rw [hsp]
      exact hθV f
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      obtain ⟨η, hη, hηV, hηΛ, hsq⟩ := hspec Y hY
      have hθO' := (hO'of θ hθΛ).1
      have hηO' := (hO'of η hηΛ).1
      apply Derivation.ext
      intro s
      apply Subtype.ext
      have := derivationExtendToExtension_apply (V := ⁅X, Y⁆) huniq (hbr θ hθ η hη)
        (fun s => by
          rw [Derivation.commutator_apply, Derivation.commutator_apply, hηV s, hθV (Y s), hθV s, hηV (X s),
            Subalgebra.coe_sub])
        (fun s hs => by
          rw [Derivation.commutator_apply]
          exact O'.sub_mem (hθO' _ (hηO' s hs)) (hηO' _ (hθO' s hs))) s
      rw [this, Derivation.commutator_apply, Derivation.commutator_apply, Subalgebra.coe_sub,
        hsp (derivationExtendToExtension K F O O' Y s), hsq s, hsq (derivationExtendToExtension K F O O' X s), hsp s]

  have hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT := by
    intro X hX Y hY
    obtain ⟨θ, hθ, hθV, hθΛ⟩ := hlift X hX
    obtain ⟨η, hη, hηV, hηΛ⟩ := hlift Y hY
    refine ⟨fun i => ?_, ⁅θ, η⁆, hbr θ hθ η hη, fun s => ?_⟩
    · obtain ⟨w, hw, hw'⟩ := hθΛ.2 i
      obtain ⟨w', hw2, hw2'⟩ := hηΛ.2 i
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨θ w' - η w, O.sub_mem (hθΛ.1 _ hw2) (hηΛ.1 _ hw)⟩, Subtype.ext ?_⟩
      have e1 : ((X (Y (x i)) : O) : E) = θ (η (x i)) := by rw [hηV (x i), hθV (Y (x i))]
      have e2 : ((Y (X (x i)) : O) : E) = η (θ (x i)) := by rw [hθV (x i), hηV (X (x i))]
      rw [Subalgebra.coe_mul, Derivation.commutator_apply, Subalgebra.coe_sub, e1, e2]
      simp only at hw' hw2'
      rw [hw2', hw', Derivation.leibniz, Derivation.leibniz, hw', hw2', smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      ring
    · rw [Derivation.commutator_apply, Derivation.commutator_apply, hηV s, hθV (Y s), hθV s, hηV (X s),
        Subalgebra.coe_sub]

  obtain ⟨-, hiff⟩ := GoodLocus.isStronglyGood_extendedDerivations_iff_of_localIndEtale_localTarget k O O' hie' TT hfree hfin hinv (derivationExtendToExtension K F O O') hIsExt

  have hEq : logFoliationOn K F O' x' = GoodLocus.extendedDerivations TT (derivationExtendToExtension K F O O') := by
    apply le_antisymm
    · intro W hW
      exact mem_span_extended_logDerivations_of_flat hx co hOO' inferInstance hΛ hΛ' hinj huniq L hOL hL hFEL hO'of W hW
    · rw [GoodLocus.extendedDerivations, Submodule.span_le]
      rintro _ ⟨V, hV, rfl⟩
      exact hextO' V hV

  let b := Module.Free.chooseBasis O TT
  let Zb : Module.Basis (Fin (Fintype.card (Module.Free.ChooseBasisIndex O TT))) O TT :=
    b.reindex (Fintype.equivFin _)
  obtain ⟨hli, hspan, -⟩ := GoodLocus.extendedDerivations_free_involutive k O O' TT _ Zb (derivationExtendToExtension K F O O') hIsExt hinv
  have hfree' : Module.Free O' (GoodLocus.extendedDerivations TT (derivationExtendToExtension K F O O')) := by
    rw [← hspan]; exact Module.Free.of_basis (Module.Basis.span hli)
  have hfin' : Module.Finite O' (GoodLocus.extendedDerivations TT (derivationExtendToExtension K F O O')) := by
    rw [← hspan]
    exact Module.Finite.span_of_finite O' (Set.finite_range _)
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [hEq]; exact hfree'
  · rw [hEq]; exact hfin'
  · rw [hEq]; exact hiff.2 hSG

end Main

end Foliation.AllRanks.Local.Slicing
