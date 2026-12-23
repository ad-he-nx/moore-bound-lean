module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk144 : stripCertificateChunkCheck30 1 stripCertificate1 36864 = true := by
  decide +kernel

theorem stripCertificate1_chunk145 : stripCertificateChunkCheck30 1 stripCertificate1 37120 = true := by
  decide +kernel

theorem stripCertificate1_chunk146 : stripCertificateChunkCheck30 1 stripCertificate1 37376 = true := by
  decide +kernel

theorem stripCertificate1_chunk147 : stripCertificateChunkCheck30 1 stripCertificate1 37632 = true := by
  decide +kernel

theorem stripCertificate1_chunk148 : stripCertificateChunkCheck30 1 stripCertificate1 37888 = true := by
  decide +kernel

theorem stripCertificate1_chunk149 : stripCertificateChunkCheck30 1 stripCertificate1 38144 = true := by
  decide +kernel

theorem stripCertificate1_chunk150 : stripCertificateChunkCheck30 1 stripCertificate1 38400 = true := by
  decide +kernel

theorem stripCertificate1_chunk151 : stripCertificateChunkCheck30 1 stripCertificate1 38656 = true := by
  decide +kernel

end HalvingLines
