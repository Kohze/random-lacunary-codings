import WalkAssumptions

open Real
noncomputable section
namespace Lacunary

def lossA (M T : ℝ) := M * log (log T) / T
def lossY (M T : ℝ) := (M+1) * log (log T)
def lossR (k T : ℝ) := 20 * k / √(log T)
def lossQ (M D T : ℝ) := (3*lossA M T + (D*(log T)^2/T^2 + lossA M T)*T)/T
def lossValue (R M D T : ℝ) :=
  discreteLoss (tailCost R (√(log T))) (lossA M T)
    (12 + 6*√(log T)*exp ((√(log T))^2/2) + (2*T)*tailCost R (√(log T)))
    (2*D*(log T)^2/T^2) (1/T) T

end Lacunary
