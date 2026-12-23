module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk112 : stripCertificateChunkCheck30 3 stripCertificate3 28672 = true := by
  decide +kernel

theorem stripCertificate3_chunk113 : stripCertificateChunkCheck30 3 stripCertificate3 28928 = true := by
  decide +kernel

theorem stripCertificate3_chunk114 : stripCertificateChunkCheck30 3 stripCertificate3 29184 = true := by
  decide +kernel

theorem stripCertificate3_chunk115 : stripCertificateChunkCheck30 3 stripCertificate3 29440 = true := by
  decide +kernel

theorem stripCertificate3_chunk116 : stripCertificateChunkCheck30 3 stripCertificate3 29696 = true := by
  decide +kernel

theorem stripCertificate3_chunk117 : stripCertificateChunkCheck30 3 stripCertificate3 29952 = true := by
  decide +kernel

theorem stripCertificate3_chunk118 : stripCertificateChunkCheck30 3 stripCertificate3 30208 = true := by
  decide +kernel

theorem stripCertificate3_chunk119 : stripCertificateChunkCheck30 3 stripCertificate3 30464 = true := by
  decide +kernel

end HalvingLines
