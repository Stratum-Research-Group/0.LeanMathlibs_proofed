import Foliation.AllRanks.Global.KummerCharts.KummerChartEtaleOff

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section K7ab

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerAct_mem_kummerChart (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) (σ : KummerGroup K G m h e) {x : E}
    (hx : x ∈ kummerChart K A G m h e) : kummerAct σ x ∈ kummerChart K A G m h e := by
  have hxL : x ∈ kummerExtension K G m h e := hx.2
  refine ⟨?_, kummerAct_mem_kummerExtension σ hxL⟩
  obtain ⟨p, hpm, hp⟩ := (hx.1 : IsIntegral A x)
  let ι : A →+* K :=
    { toFun := fun a => ⟨a, hAK a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  set L := kummerExtension K G m h e
  have hval : ∀ y : L, aeval (y : E) (p.map ι) = ((aeval y (p.map ι) : L) : E) := fun y =>
    (Polynomial.aeval_algHom_apply L.val y (p.map ι))
  have hmapE : ∀ y : E, aeval y (p.map ι) = eval₂ (algebraMap A E) y p := by
    intro y
    rw [aeval_def, eval₂_map]
    rfl
  have h0 : aeval (⟨x, hxL⟩ : L) (p.map ι) = 0 := by
    apply Subtype.val_injective
    rw [← hval, hmapE]
    exact hp
  have h1 : aeval (σ ⟨x, hxL⟩) (p.map ι) = 0 := by
    rw [show (σ ⟨x, hxL⟩ : L) = σ.toAlgHom ⟨x, hxL⟩ from rfl, Polynomial.aeval_algHom_apply, h0, _root_.map_zero]
  refine ⟨p, hpm, ?_⟩
  rw [kummerAct_eq_of_mem σ hxL, ← hmapE, hval, h1]
  rfl

noncomputable def kummerChartAct (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) (σ : KummerGroup K G m h e) :
    kummerChart K A G m h e →+* kummerChart K A G m h e where
  toFun x := ⟨kummerAct σ x, kummerAct_mem_kummerChart K A G m h e hAK σ x.2⟩
  map_one' := Subtype.ext (kummerAct_of_mem_base σ (one_mem K))
  map_mul' x y := Subtype.ext (kummerAct_map_mul σ x.2.2 y.2.2)
  map_zero' := Subtype.ext (kummerAct_of_mem_base σ (zero_mem K))
  map_add' x y := Subtype.ext (kummerAct_map_add σ x.2.2 y.2.2)

theorem kummerAct_mem_kummerChartExtIdeal (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) (σ : KummerGroup K G m h e)
    (x y : kummerChart K A G m h e) (hxy : (y : E) = kummerAct σ x) (hx : x ∈ kummerChartExtIdeal K A piA G m h e) :
    y ∈ kummerChartExtIdeal K A piA G m h e := by
  have hle : kummerChartExtIdeal K A piA G m h e ≤ (kummerChartExtIdeal K A piA G m h e).comap (kummerChartAct K A G m h e hAK σ) := by
    unfold kummerChartExtIdeal
    rw [Ideal.span_le]
    rintro z ⟨a, ha, haz⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have : kummerChartAct K A G m h e hAK σ z = z := by
      apply Subtype.ext
      show kummerAct σ (z : E) = z
      rw [← haz]
      exact kummerAct_of_mem_base σ (hAK _ a.2)
    rw [this]
    exact Ideal.subset_span ⟨a, ha, haz⟩
  have := hle hx
  have hy : y = kummerChartAct K A G m h e hAK σ x := Subtype.ext hxy
  rw [hy]
  exact this

end K7ab

end Foliation.AllRanks.Global.KummerCharts
