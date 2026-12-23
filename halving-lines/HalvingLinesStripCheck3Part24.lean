module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk192 : stripCertificateChunkCheck30 3 stripCertificate3 49152 = true := by
  decide +kernel

end HalvingLines
