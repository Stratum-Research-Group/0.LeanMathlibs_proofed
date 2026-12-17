import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness
import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale
import Foliation.CodimOne.PowerSeries.TranscendenceBasisDualDerivations
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_derivation_of_ker_stable [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    {M : Type*} [CommRing M] (p : M →+* E) (hk : ∀ r : k, ∃ m, p m = algebraMap k E r)
    (hKp : K ≤ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range p)))
    (Dm : M → M) (hadd : ∀ a b, Dm (a + b) = Dm a + Dm b) (hmul : ∀ a b, Dm (a * b) = a * Dm b + b * Dm a)
    (hker : ∀ f, p f = 0 → p (Dm f) = 0) (hkill : ∀ (r : k) (m : M), p m = algebraMap k E r → p (Dm m) = 0) :
    ∃ t : Derivation k E E, ∀ m, t (p m) = p (Dm m) := by
  classical
  let S : Subalgebra k E :=
    { carrier := Set.range p
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul p a b⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add p a b⟩
      algebraMap_mem' := fun r => hk r }
  have hsub : ∀ a b, Dm (a - b) = Dm a - Dm b := by
    intro a b
    have h := hadd (a - b) b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hwd : ∀ m m', p m = p m' → p (Dm m) = p (Dm m') := by
    intro m m' h
    have h0 := hker (m - m') (by rw [map_sub, h, sub_self])
    rw [hsub, map_sub, sub_eq_zero] at h0
    exact h0
  let pre : S → M := fun y => Classical.choose y.2
  have hpre : ∀ y : S, p (pre y) = y := fun y => Classical.choose_spec y.2
  let dfun : S → S := fun y => ⟨p (Dm (pre y)), ⟨_, rfl⟩⟩
  have hdv : ∀ (y : S) (m : M), p m = y → (dfun y : E) = p (Dm m) := by
    intro y m hm
    exact hwd _ _ ((hpre y).trans hm.symm)
  let dlin : S →ₗ[k] S :=
    { toFun := dfun
      map_add' := by
        intro y z
        apply Subtype.ext
        obtain ⟨a, ha⟩ := y.2
        obtain ⟨b, hb⟩ := z.2
        have e : p (a + b) = ((y + z : S) : E) := by rw [map_add, ha, hb]; rfl
        rw [hdv (y + z) (a + b) e, hadd, map_add, ← hdv y a ha, ← hdv z b hb]
        rfl
      map_smul' := by
        intro r y
        apply Subtype.ext
        obtain ⟨a, ha⟩ := y.2
        obtain ⟨c, hc⟩ := hk r
        have e : p (c * a) = ((r • y : S) : E) := by
          rw [map_mul, hc, ha, Algebra.smul_def]; rfl
        rw [hdv (r • y) (c * a) e, hmul, map_add, map_mul, map_mul, hkill r c hc, mul_zero, add_zero, hc,
          ← hdv y a ha]
        show _ = ((r • dfun y : S) : E)
        rw [Algebra.smul_def]
        rfl }
  let d : Derivation k S S := Derivation.mk' dlin (by
    intro y z
    apply Subtype.ext
    obtain ⟨a, ha⟩ := y.2
    obtain ⟨b, hb⟩ := z.2
    have e : p (a * b) = ((y * z : S) : E) := by rw [map_mul, ha, hb]; rfl
    show (dfun (y * z) : E) = ((y • dfun z + z • dfun y : S) : E)
    rw [hdv (y * z) (a * b) e, hmul, map_add, map_mul, map_mul, ha, hb, ← hdv y a ha, ← hdv z b hb]
    rfl)
  have hd : ∀ m, ((d ⟨p m, ⟨m, rfl⟩⟩ : S) : E) = p (Dm m) := fun m => hdv _ m rfl

  have hSeq : (Algebra.adjoin k (Set.range p) : Set E) = (S : Set E) := by
    apply le_antisymm
    · exact Algebra.adjoin_le (fun x hx => hx)
    · exact Algebra.subset_adjoin
  let L : IntermediateField k E := InvariantIdeals.fractionFieldIn S
  have hKL : K ≤ L := by
    intro x hx
    have h := hKp hx
    show x ∈ IntermediateField.adjoin k (S : Set E)
    rw [← hSeq]
    exact h
  have hSL : ∀ a ∈ S, a ∈ L := fun a ha => IntermediateField.subset_adjoin k _ ha
  letI := InvariantIdeals.algebraOfLe L S hSL
  haveI := InvariantIdeals.algebraOfLe_isFractionRing L S hSL InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn
  haveI : Algebra.FormallyEtale S L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  haveI : IsScalarTower k S L := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  let dL : Derivation k S L := (Algebra.linearMap S L).compDer d
  obtain ⟨D', hD'⟩ := Curves.GaloisCharts.derivation_extend_of_formallyEtale (R := k) (S := S) (T := L) (M := L) dL
  haveI : Algebra.IsAlgebraic L E := ⟨fun y => by
    obtain ⟨q, hq, hqy⟩ := hK.isAlgebraic y
    let φ : K →+* L :=
      { toFun := fun a => ⟨a, hKL a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Injective φ := fun a b hab => Subtype.ext (congrArg (fun z : L => (z : E)) hab)
    refine ⟨q.map φ, (Polynomial.map_ne_zero_iff hφ).2 hq, ?_⟩
    have hc : (algebraMap L E).comp φ = algebraMap K E := RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
    exact hqy⟩
  obtain ⟨θ, hθ⟩ := CodimOne.PowerSeries.exists_derivation_extend_of_isAlgebraic (k := k) L ((Algebra.linearMap L E).compDer D')
  refine ⟨θ, fun m => ?_⟩
  have hmS : p m ∈ S := ⟨m, rfl⟩
  have h1 := hθ ⟨p m, hSL _ hmS⟩
  have h2 := hD' ⟨p m, hmS⟩
  have e1 : algebraMap L E ⟨p m, hSL _ hmS⟩ = p m := rfl
  have e2 : (⟨p m, hSL _ hmS⟩ : L) = algebraMap S L ⟨p m, hmS⟩ := rfl
  rw [e1] at h1
  rw [h1]
  show ((D' ⟨p m, hSL _ hmS⟩ : L) : E) = _
  rw [e2, h2]
  show ((d ⟨p m, hmS⟩ : S) : E) = _
  exact hd m

end Foliation.AllRanks.Global.Stages
