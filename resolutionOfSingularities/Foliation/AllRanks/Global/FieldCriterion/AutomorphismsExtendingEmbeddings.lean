import Foliation.AllRanks.Global.FieldCriterion.RootsInHenselianValuationRing
import Foliation.Curves.LocalToGlobal.KummerCoverEssentiallyEtale
import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem algebra_isAlgebraic_of_compatible_map (K : IntermediateField k E) (halg : Algebra.IsAlgebraic K E) (F : Type u) [Field F]
    [Algebra F E] (ι : K →+* F) (hι : ∀ a : K, algebraMap F E (ι a) = a) : Algebra.IsAlgebraic F E := by
  letI : Algebra K F := ι.toAlgebra
  haveI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq (fun a => (hι a).symm)
  exact ⟨fun z => IsAlgebraic.tower_top (L := F) (halg.isAlgebraic z)⟩

theorem mem_adjoin_of_mem_fracE {R : Subalgebra k E} {z : E} (hz : z ∈ Stages.fracE R) :
    z ∈ IntermediateField.adjoin k (R : Set E) := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hz
  exact (IntermediateField.adjoin k (R : Set E)).div_mem (IntermediateField.subset_adjoin k _ ha)
    (IntermediateField.subset_adjoin k _ hb)

theorem exists_algEquiv_extending_ringHom (K : IntermediateField k E) (hE : IsAlgClosed E) (halg : Algebra.IsAlgebraic K E)
    (R S : Subalgebra k E) (hRS : R ≤ S) (hK : ∀ a : K, (a : E) ∈ Stages.fracE R) (j : S →+* E)
    (hj : ∀ r : E, ∀ hr : r ∈ R, j ⟨r, hRS hr⟩ = r) :
    ∃ τ : E ≃ₐ[K] E, (∀ z ∈ IntermediateField.adjoin k (R : Set E), τ z = z) ∧ ∀ s : S, τ s = j s := by
  classical

  set FR := IntermediateField.adjoin k (R : Set E) with hFR
  have hKFR : ∀ a : K, (a : E) ∈ FR := fun a => mem_adjoin_of_mem_fracE (hK a)
  have halgFR : Algebra.IsAlgebraic FR E :=
    algebra_isAlgebraic_of_compatible_map K halg FR
      { toFun := fun a => ⟨a, hKFR a⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl } (fun a => rfl)
  letI iRFR := Curves.LocalToGlobal.algebraToFractionField R
  haveI hfrR := Curves.LocalToGlobal.isFractionRing_adjoin R
  haveI : IsScalarTower R FR E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have halgR : ∀ z : E, IsAlgebraic R z := fun z =>
    (IsFractionRing.isAlgebraic_iff R FR E).2 (halgFR.isAlgebraic z)

  letI iRS : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hjinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    by_contra hs0
    have hsalg : IsAlgebraic R s :=
      (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom R S E) Subtype.val_injective).1 (halgR s)
    apply Ideal.comap_ne_bot_of_algebraic_mem hs0 (I := RingHom.ker j) (RingHom.mem_ker.2 hs) hsalg
    rw [eq_bot_iff]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker] at hr
    have h1 : j ⟨(r : E), hRS r.2⟩ = (r : E) := hj r r.2
    have h2 : algebraMap R S r = ⟨(r : E), hRS r.2⟩ := rfl
    rw [h2, h1] at hr
    rw [Ideal.mem_bot]
    exact Subtype.ext hr

  set FS := IntermediateField.adjoin k (S : Set E) with hFS
  letI iSFS := Curves.LocalToGlobal.algebraToFractionField S
  haveI hfrS := Curves.LocalToGlobal.isFractionRing_adjoin S
  let ψ : FS →+* E := IsFractionRing.lift hjinj
  have hψ : ∀ s : S, ψ (algebraMap S FS s) = j s := fun s => IsFractionRing.lift_algebraMap hjinj s
  have hRFS : ∀ z ∈ FR, z ∈ FS := fun z hz =>
    (IntermediateField.adjoin.mono k _ _ (fun x hx => hRS hx)) hz
  have halgFS : Algebra.IsAlgebraic FS E :=
    algebra_isAlgebraic_of_compatible_map K halg FS
      { toFun := fun a => ⟨a, hRFS _ (hKFR a)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl } (fun a => rfl)

  have hψR : ∀ z : E, ∀ hz : z ∈ FR, ψ ⟨z, hRFS z hz⟩ = z := by
    intro z hz
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := Curves.LocalToGlobal.exists_div_of_mem_adjoin_subalgebra R hz
    have ea : ψ ⟨a, hRFS a (IntermediateField.subset_adjoin k _ ha)⟩ = a := by
      have := hψ ⟨a, hRS ha⟩
      rw [hj a ha] at this
      exact this
    have eb : ψ ⟨b, hRFS b (IntermediateField.subset_adjoin k _ hb)⟩ = b := by
      have := hψ ⟨b, hRS hb⟩
      rw [hj b hb] at this
      exact this
    have hdiv : (⟨a / b, hRFS _ hz⟩ : FS) = ⟨a, hRFS a (IntermediateField.subset_adjoin k _ ha)⟩ /
        ⟨b, hRFS b (IntermediateField.subset_adjoin k _ hb)⟩ := Subtype.ext rfl
    rw [hdiv, map_div₀, ea, eb]

  let F' := ψ.fieldRange
  have hKF' : ∀ a : K, (a : E) ∈ F' := fun a => ⟨⟨a, hRFS _ (hKFR a)⟩, hψR a (hKFR a)⟩
  have halgF' : Algebra.IsAlgebraic F' E :=
    algebra_isAlgebraic_of_compatible_map K halg F'
      { toFun := fun a => ⟨a, hKF' a⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl } (fun a => rfl)
  haveI : IsAlgClosure FS E := ⟨hE, halgFS⟩
  haveI : IsAlgClosure F' E := ⟨hE, halgF'⟩
  let σ₀ : E ≃+* E := IsAlgClosure.equivOfEquiv E E ψ.rangeRestrictFieldEquiv
  have hσ₀ : ∀ x : FS, σ₀ (x : E) = ψ x := by
    intro x
    have := IsAlgClosure.equivOfEquiv_algebraMap E E ψ.rangeRestrictFieldEquiv x
    exact this
  have hfixFR : ∀ z ∈ FR, σ₀ z = z := fun z hz => (hσ₀ ⟨z, hRFS z hz⟩).trans (hψR z hz)
  let τ : E ≃ₐ[K] E := AlgEquiv.ofRingEquiv (f := σ₀) (fun a => hfixFR _ (hKFR a))
  refine ⟨τ, fun z hz => hfixFR z hz, fun s => ?_⟩
  show σ₀ (s : E) = j s
  rw [← hψ s]
  exact hσ₀ (algebraMap S FS s)

end Foliation.AllRanks.Global.FieldCriterion
