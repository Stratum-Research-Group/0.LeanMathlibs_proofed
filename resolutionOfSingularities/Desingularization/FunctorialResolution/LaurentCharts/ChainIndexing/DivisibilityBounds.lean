import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
universe u

section

section

variable {A L : Type u} [CommRing A] [Field L] (ψ : A →+* L) (S : Subring L)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll (J : Ideal A) (y : L) : Prop := ∀ c ∈ J, ψ c * y⁻¹ ∈ S

variable {ψ S}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (hψ : ∀ a, ψ a ∈ S) {T : Set A} {y : L} (h : ∀ c ∈ T, ψ c * y⁻¹ ∈ S) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S (Ideal.span T) y := by
  intro c hc
  induction hc using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x z _ _ hx hz =>
    rw [map_add, add_mul]
    exact S.add_mem hx hz
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact S.mul_mem (hψ a) hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_mul {J₁ J₂ : Ideal A} {y₁ y₂ : L} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S J₁ y₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S J₂ y₂) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S (J₁ * J₂) (y₁ * y₂) := by
  intro c hc
  refine Submodule.mul_induction_on hc (fun x hx z hz => ?_) (fun x z hx hz => ?_)
  · have e : ψ (x * z) * (y₁ * y₂)⁻¹ = (ψ x * y₁⁻¹) * (ψ z * y₂⁻¹) := by
      rw [map_mul, mul_inv]
      ring
    rw [e]
    exact S.mul_mem (h₁ x hx) (h₂ z hz)
  · rw [map_add, add_mul]
    exact S.add_mem hx hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_top (hψ : ∀ a, ψ a ∈ S) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S ⊤ (1 : L) := fun c _ => by
  simpa using hψ c

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_pow (hψ : ∀ a, ψ a ∈ S) {J : Ideal A} {y : L} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S J y) (n : ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S (J ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_top hψ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_mul ih h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.isIntegral_div_of_mem_integralClosureSet (hψ : ∀ a, ψ a ∈ S) {J : Ideal A} {y : L} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll ψ S J y) {b : A}
    (hb : b ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J) : IsIntegral S (ψ b * y⁻¹) := by
  let ev : Polynomial A →+* L := Polynomial.eval₂RingHom ψ y⁻¹
  have hev : ∀ p ∈ reesAlgebra J, ev p ∈ S := by
    intro p hp
    show Polynomial.eval₂ ψ y⁻¹ p ∈ S
    rw [Polynomial.eval₂_eq_sum_range]
    refine S.sum_mem fun i _ => ?_
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_pow hψ h i (p.coeff i) ((mem_reesAlgebra_iff J p).1 hp i)
    rwa [inv_pow]
  let φ : reesAlgebra J →+* S :=
    (ev.comp (reesAlgebra J).val.toRingHom).codRestrict S fun p => hev p.1 p.2
  have hcomp : (algebraMap S L).comp φ = ev.comp (algebraMap (reesAlgebra J) (Polynomial A)) := by
    ext p
    rfl
  have := IsIntegral.map_of_comp_eq φ ev hcomp hb
  simpa [ev] using this

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral {X G : Set (FractionRing A)} {g z : FractionRing A}
    (hz : IsIntegral (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g) z) : z ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g :=
  _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_integrallyClosed (A := A) X G g z hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ X) :
    x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ G) :
    x * g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, ← Ring.inverse_eq_inv]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := ⟨x * Ring.inverse g, Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra_of_mem_integralClosureSet {X G : Set (FractionRing A)} {g : FractionRing A} {J : Ideal A}
    {y : FractionRing A}
    (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll (algebraMap A (FractionRing A)) (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g).toSubring J y) {b : A}
    (hb : b ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J) : algebraMap A (FractionRing A) b * y⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral ?_
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.isIntegral_div_of_mem_integralClosureSet (S := (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g).toSubring)
    (fun a => (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g).algebraMap_mem a) h hb

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
