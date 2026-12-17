import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.AllRanks.Local.Slicing.CompletionToPowerSeriesFlat
import Foliation.AllRanks.Local.Slicing.DerivationExtensionToPowerSeries
import Foliation.AllRanks.Local.Slicing.HenselizationToPowerSeriesCoordinates
import Foliation.AllRanks.Local.Slicing.DerivationModuleFlatDescent
import Foliation.AllRanks.Local.Slicing.HenselizationDerivations
import Foliation.AllRanks.Local.Slicing.TwistedDerivations
import Foliation.CodimOne.Local.HenselizationAtOriginRegular
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Hens

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]
  {κ : IntermediateField k E} {A : Subalgebra k E} {V : Type} [Fintype V] {y : V → A}

def coeffFieldToRingHom (hk : ∀ c ∈ κ, c ∈ A) : κ →+* A where
  toFun c := ⟨c, hk c c.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

theorem charZero_coeffField : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective

theorem isHenselizationAtOrigin_of_isHenselizationAtOrigin (hH : IsHenselizationAtOrigin κ A y) :
    letI := (coeffFieldToRingHom hH.1).toAlgebra; Statement.IsHenselizationAtOrigin κ A y := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  letI := (coeffFieldToRingHom hk).toAlgebra
  refine ⟨hHL, hy, hspan, ?_⟩
  intro B _ _ _ b hb
  obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
  refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
  intro ψ' hψ'
  have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
    have e : (⟨(c : E), h⟩ : A) = algebraMap κ A c := Subtype.ext rfl
    rw [e]; exact ψ'.commutes c, hψ'⟩
  ext z; exact congrArg (fun g : A →+* B => g z) this

theorem isRegularLocalRing_hensOrigin (hH : IsHenselizationAtOrigin κ A y) : IsRegularLocalRing A := by
  letI := (coeffFieldToRingHom hH.1).toAlgebra
  haveI := charZero_coeffField (κ := κ)
  exact CodimOne.Local.isRegularLocalRing_of_isHenselizationAtOrigin y (isHenselizationAtOrigin_of_isHenselizationAtOrigin hH)

theorem derivation_eq_zero_of_kills_coeffField_and_vars (hH : IsHenselizationAtOrigin κ A y) (X : Derivation k A A)
    (hκ : ∀ (c : E) (h : c ∈ κ), X ⟨c, hH.1 c h⟩ = 0) (hy : ∀ v, X (y v) = 0) : X = 0 := by
  have hκ' : ∀ (c : E) (_ : c ∈ κ) (h' : c ∈ A), X ⟨c, h'⟩ = 0 := fun c h _ => hκ c h
  clear hκ
  obtain ⟨hk, hHL, hym, -, hUP⟩ := hH
  letI : HenselianLocalRing A := hHL
  haveI hAL : IsLocalRing A := hHL.toIsLocalRing
  letI : Module Aᵐᵒᵖ A := Module.compHom A ((RingEquiv.toOpposite A).symm : Aᵐᵒᵖ →+* A)
  have : IsCentralScalar A A := ⟨fun _ _ => rfl⟩
  letI aB : Algebra κ (TrivSqZeroExt A A) := ((TrivSqZeroExt.inlHom A A).comp (coeffFieldToRingHom hk)).toAlgebra
  have hB : HenselianLocalRing (TrivSqZeroExt A A) := trivSqZeroExt_henselianLocalRing
  have hmem : ∀ (x : TrivSqZeroExt A A), x.fst ∈ maximalIdeal A → x ∈ maximalIdeal (TrivSqZeroExt A A) := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]; exact (mem_maximalIdeal _).mp hx
  let ψ1 : A →+* TrivSqZeroExt A A :=
    { toFun := fun z => TrivSqZeroExt.inl z + TrivSqZeroExt.inr (X z)
      map_one' := by ext <;> simp
      map_mul' := fun a b => by
        ext
        · simp
        · simp [Derivation.leibniz]; try (first | rfl | ring)
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp [add_left_comm, add_assoc] }
  have hψ1 : ∀ z, ψ1 z = TrivSqZeroExt.inl z + TrivSqZeroExt.inr (X z) := fun z => rfl
  obtain ⟨ψ, -, huniq⟩ := hUP (TrivSqZeroExt A A) (fun v => TrivSqZeroExt.inl (y v))
    (fun v => hmem _ (by simpa using hym v))
  have e1 : ψ1 = ψ := huniq ψ1 ⟨fun c h => by
      rw [hψ1, hκ' c c.2 h, TrivSqZeroExt.inr_zero, add_zero]; rfl,
    fun v => by rw [hψ1, hy v, TrivSqZeroExt.inr_zero, add_zero]⟩
  have e2 : (TrivSqZeroExt.inlHom A A) = ψ := huniq _ ⟨fun c h => rfl, fun v => rfl⟩
  refine Derivation.ext fun z => ?_
  have h1 : (ψ1 z).snd = X z := by simp [ψ1]
  rw [← h1, e1, ← e2]
  simp

theorem derivation_kills_coeffField_of_kills_generators {d : ℕ} (hk : ∀ c ∈ κ, c ∈ A) (tE : Fin d → A)
    (halg : ∀ z : A, (z : E) ∈ κ ↔ IsAlgebraic (Algebra.adjoin k (Set.range fun j => ((tE j : A) : E))) (z : E))
    (X : Derivation k A A) (ht : ∀ j, X (tE j) = 0) : ∀ (c : E) (h : c ∈ κ), X ⟨c, hk c h⟩ = 0 := by
  intro c hc
  set S := Algebra.adjoin k (Set.range fun j => ((tE j : A) : E))
  have hSA : S ≤ A := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨j, rfl⟩; exact (tE j).2
  have hXS : ∀ s : S, X (Subalgebra.inclusion hSA s) = 0 := by
    intro ⟨s, hs⟩
    show X ⟨s, hSA hs⟩ = 0
    refine Algebra.adjoin_induction (hx := hs) (p := fun s hs => X ⟨s, hSA hs⟩ = 0) ?_ ?_ ?_ ?_
    · rintro _ ⟨j, rfl⟩; exact ht j
    · intro r
      have : (⟨algebraMap k E r, hSA (S.algebraMap_mem r)⟩ : A) = algebraMap k A r := rfl
      rw [this, Derivation.map_algebraMap]
    · intro a b ha hb h1 h2
      have : (⟨a + b, hSA (S.add_mem ha hb)⟩ : A) = ⟨a, hSA ha⟩ + ⟨b, hSA hb⟩ := rfl
      rw [this, map_add, h1, h2, add_zero]
    · intro a b ha hb h1 h2
      have : (⟨a * b, hSA (S.mul_mem ha hb)⟩ : A) = ⟨a, hSA ha⟩ * ⟨b, hSA hb⟩ := rfl
      rw [this, Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]
  obtain ⟨p, hp0, hpz⟩ := (halg ⟨c, hk c hc⟩).1 hc
  let q : Polynomial A := p.map (Subalgebra.inclusion hSA)
  have hinj : Function.Injective (Subalgebra.inclusion hSA) := Subalgebra.inclusion_injective hSA
  have hq0 : q ≠ 0 := by
    intro h; apply hp0
    exact (Polynomial.map_eq_zero_iff hinj).1 h
  have hqz : q.eval ⟨c, hk c hc⟩ = 0 := by
    have hc' : (A.val.toRingHom : A →+* E).comp (Subalgebra.inclusion hSA : S →+* A) = algebraMap S E := by
      ext; rfl
    apply Subtype.val_injective
    show A.val.toRingHom (q.eval _) = A.val.toRingHom 0
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hc', map_zero]
    simpa [Polynomial.aeval_def] using hpz
  have hA : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  have h1 : IsTwistedDerivation A.val.toRingHom (fun a : A => ((X a : A) : E)) :=
    ⟨fun a b => by simp, fun a b => by simp [Derivation.leibniz, add_comm]⟩
  have h2 : IsTwistedDerivation A.val.toRingHom (fun _ : A => (0 : E)) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  have := twistedDerivation_eq_of_isAlgebraic (L := E) (φ := A.val.toRingHom) Subtype.val_injective h1 h2
    ⟨c, hk c hc⟩ q hq0 hqz (fun n => by
      show ((X (q.coeff n) : A) : E) = 0
      rw [Polynomial.coeff_map]
      show ((X (Subalgebra.inclusion hSA (p.coeff n)) : A) : E) = 0
      rw [hXS]; rfl)
  exact Subtype.val_injective this

end Hens

end Foliation.AllRanks.Local.Slicing
